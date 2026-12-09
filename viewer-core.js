/*! viewer-core.js — P78 cislunar mission viewer (simulation + renderer + loop).
 *
 *  Extracted from moon3.html so the viewer can run first-party in the page (no iframe).
 *  moon3.html stays the "studio" (controls + export) on top of this same core.
 *
 *  Usage (site / island):
 *    import { createViewer } from 'viewer-core';
 *    const v = createViewer(canvasEl, { interactive:false, P:{mode:'mission',...}, S:{...},
 *                                       labels:false, labelSet:['earth','moon','otv','tanker','depot'],
 *                                       orbitLabels:false,
 *                                       onCamera:(cam)=>{}, onTelemetry:(t)=>{} });
 *    v.resize(w, h);      // call from a ResizeObserver, or pass {width,height} in config
 *    v.pause(); v.play(); v.destroy();
 *
 *  Scroll-scrubbing / host-driven playback:
 *    v.seek(0.42);                  // 0..1 through the mission loop; repaints the live canvas
 *    v.seek(3200, {index:true});    // or an absolute sample index (0..v.lastHead())
 *  seek() stops the rAF loop (it would otherwise overwrite the frame) and fires onTelemetry for
 *  the sought frame, so a HUD tracks the scrub. v.play() hands control back to the loop.
 *  Drive it from scroll:  v.seek(scrolledFractionOfSection)
 *
 *  Live toggles for host UI buttons — all cheap, none recompute the trajectory:
 *    v.setConfig({ labels:true });                    // body labels (Earth / Moon / OTV / Tanker / Depot)
 *    v.setConfig({ orbitLabels:true });               // orbit phase tags (LEO / TLI / LLO / TEI / Moon's orbit)
 *    v.setConfig({ P:{ phaseColors:true } });         // colour the orbit by mission phase (PHASE_RGB below)
 *    v.setConfig({ P:{ showMoon:true } });            // draw the Moon's orbit ellipse
 *  Phase colours and the orbit tags share one palette, so a "phase colours" button and a
 *  "labels" button stay visually consistent. Read current values back via getState().P.
 *
 *  onTelemetry(payload)  — called from the frame loop, throttled ~8 Hz, mission mode only. v1.1:
 *    { phase:'LEO'|'TLI'|'LLO', label, body:'earth'|'moon', progress:0..1,
 *      speed (km/s, vis-viva), altitude (km above primary surface),
 *      distToMoon / distToMoonSurface (km, centre / surface),
 *      distToEarth / distToEarthSurface (km, centre / surface),
 *      apoapsis, periapsis (km altitude), eccentricity, period (h),
 *      trueAnomaly (deg), flightPathAngle (deg),
 *      t (mission-elapsed days, real), tRemaining (days), version:'1.1', phaseChanged?:true }
 *    getState().telemetry returns the same payload for one-shot reads (no phaseChanged).
 *    All units/calcs are computed in-core (real two-body values); the host only renders.
 *
 *  SSR-safe: NO window / document / location access at module top level — everything
 *  DOM-touching lives inside createViewer / resize / handlers. Safe to `import` under Node.
 */

export function createViewer(canvas, config) {
  config = config || {};
  function assign(base, over){ if(over) for(var kk in over){ if(Object.prototype.hasOwnProperty.call(over,kk)) base[kk]=over[kk]; } return base; }
  function nowMs(){ return (typeof performance!=='undefined' && performance.now) ? performance.now() : (+new Date()); }
  function raf(fn){ return (typeof requestAnimationFrame!=='undefined') ? requestAnimationFrame(fn) : setTimeout(function(){fn(nowMs());}, 16); }
  function caf(id){ if(id==null) return; if(typeof cancelAnimationFrame!=='undefined') cancelAnimationFrame(id); else clearTimeout(id); }
  function dprGet(){ return Math.min((typeof window!=='undefined' && window.devicePixelRatio) || 1, 2); }

  // ---------- constants ----------
  var DEG=Math.PI/180, DAY=86400, TWO=2*Math.PI;
  var muE=398600.4418, muM=4902.800, R_E=6371, R_M=1737.4;
  var aMoon=384400, eMoon=0.0549, iMoon=5.145*DEG, Tmoon=27.321661;   // Moon around Earth (days)
  var lagR=aMoon*Math.cbrt((muM/(muE+muM))/3);        // Earth–Moon L1/L2 distance from the Moon (~61,000 km)
  var STAGE_R=15000;                                   // schematic staging-orbit radius (support sat)
  var CAM_W=TWO/24000;
  var R_GEO=42164, R_TLI=405500;                       // geostationary radius · lunar-distance apogee (destinations mode)
  // ── COSMETIC RADIAL MAP (destinations mode only) ──────────────────────────────────────────
  // True radii span 1.06 → 63.6 Earth radii, so nothing drawn to scale shows LEO and the lunar
  // arc in one frame. rmap() remaps radius (true km → drawn km), log-interpolated between the
  // RMAP anchors, direction untouched: each destination lands where it LOOKS best. The stored
  // telemetry keeps the TRUE elements, so a host readout still reports real numbers.
  // Anchors, ×R_E drawn:  surface 1.00 · LEO 2.20 · GEO 5.00 · lunar 30.0 — tune column two only.
  // Earth is always drawn at 1.00, so these also set how SMALL the planet reads: it ends up
  // 1/rMax of the frame's half-width, with rMax = (lunar + GEO)/2 — see the framing note below.
  // So this column is also the lever for how BIG Earth and the inner orbits read: pulling the
  // lunar anchor out and the inner ones in raises rMax, which shrinks Earth, LEO and GEO inside
  // the same pixel width (the drawing's width is set by the canvas, not by rMax) and leaves the
  // lunar ellipse towering over them. Keep the spacing UNEVEN in ratio: when each anchor is the
  // same multiple of the last, every transfer ellipse comes out the same shape and none of them
  // reads as dramatic. 3.20/8.00/20.0 were each ×2.5, which is exactly why they all looked alike.
  // Column one of the LEO row is rewritten per compute to whatever parking altitude is flown.
  var RMAP=[[R_E,R_E*1.00],[R_E+400,R_E*2.20],[R_GEO,R_E*5.00],[R_TLI,R_E*30.0]];
  function rmap(r){
    if(r<=RMAP[0][0]) return r*RMAP[0][1]/RMAP[0][0];                       // inside the surface: plain linear
    var i,a,b,f; for(i=1;i<RMAP.length;i++){ if(r<=RMAP[i][0]||i===RMAP.length-1){
      a=RMAP[i-1];b=RMAP[i];f=(Math.log(r)-Math.log(a[0]))/(Math.log(b[0])-Math.log(a[0]));
      return Math.exp(Math.log(a[1])+f*(Math.log(b[1])-Math.log(a[1]))); } }
    return r; }
  function remap(pt){ var r=Math.sqrt(pt[0]*pt[0]+pt[1]*pt[1]+pt[2]*pt[2]); if(r<1e-6) return [0,0,0];
    var sc=rmap(r)/r; return [pt[0]*sc,pt[1]*sc,pt[2]*sc]; }

  // ---------- state (config-seeded) ----------
  var P = assign({mode:'orbit',dest:'leo',primary:'moon',alt:100,e:0,inc:90,mag:22,span:8,raise:3,coast:1,periodMul:12,animDur:60,roundTrip:true,lloAlt:100,lloInc:90,showMoon:false,showSats:true,showLag:false,showTrail:true,showHop:true,showFleet:false,fleetDist:false,fleetTrail:false,fleetCount:12,trailLen:1,showBurns:false,phaseColors:false,sun:false}, config.P);
  var S = assign({sat:'#EAF1FF',moon:'#B9C2D0',earth:'#5C8CFF',ref:'#454b58',bg:'#000000',lw:1,glow:1,refop:0.55,tilt:49,drift:0}, config.S);
  var zoom = config.zoom!=null ? config.zoom : 1;
  var camYaw=0, panX=0, panY=0, camPhi=0, renderPhi=0;   // renderPhi = the phi paint() is currently drawing at → lets bodyOrDot rotate a globe with the camera
  var cxFrac = config.cx!=null ? config.cx : 0.5;      // scene centre as a fraction of W/H (default 0.5 = middle).
  var cyFrac = config.cy!=null ? config.cy : 0.5;      // e.g. cy:0.7 drops the scene into the lower gap behind copy.
  var bscaleVal = config.bscale!=null ? config.bscale : 1;
  var markScale = config.markScale!=null ? config.markScale : 1;        // host multiplier for the depot/rocket/drone dot sizes (e.g. 0.4 on a zoomed-out backdrop). Strokes use lw.
  var labelScale = config.labelScale!=null ? config.labelScale : 1;     // host multiplier for body-label font size (default 1). Labels also track markScale gently (√) so they shrink with the dots on a backdrop.
  var labels = !!config.labels;                                         // draw a small label next to each body (default false)
  var labelSet = config.labelSet || null;                               // optional pick: ['earth','moon','depot','drone']; null = all
  var orbitLabels = !!config.orbitLabels;                               // draw phase tags on the arcs (LEO / TLI / LLO / TEI / Moon's orbit), coloured per phase
  var cycleTrail = !!config.cycle;                                       // let head run PAST one loop so drawFrame marks the trail 'wrapped': the path builds on the first pass, then stays whole while the vehicle keeps going round. Without it the loop restarts from empty every pass, which blinks.
  var playOnce = !!config.once;                                          // run the loop ONCE and hold the finished frame, instead of looping forever (site strip: draws itself on scroll-in, then rests as a diagram). play() replays it.
  var onDone = typeof config.onDone==='function' ? config.onDone : null;  // fired once when a playOnce run reaches its end
  var envLive = config.env!=null ? config.env : 1;                       // live opacity envelope on the trail and the moving marks, NOT the bodies — a host fades this to cross between runs while Earth stays put
  var growTrail = !!config.growTrail;                                    // live trail BUILDS from empty each loop instead of wrapping in pre-drawn (strip: each destination draws itself)
  var transparent = !!config.transparent;                                // live loop paints no sky — the host page's background shows through (site strip)
  var interactive = config.interactive !== false;                       // default true; site backdrop passes false
  var wheelModifierOnly = !!config.wheelModifierOnly;                    // for interactive embeds inside a scrolling page
  var onCamera = typeof config.onCamera==='function' ? config.onCamera : null;
  var onTelemetry = typeof config.onTelemetry==='function' ? config.onTelemetry : null;
  var TEL_VERSION='1.1', telHead=0, lastTel=0, TEL_MS=125, lastPhaseLabel=null;   // telemetry payload schema v1.1; emit ~8 Hz
  var reduce = config.reducedMotion!=null ? config.reducedMotion
             : (typeof window!=='undefined' && window.matchMedia ? window.matchMedia('(prefers-reduced-motion: reduce)').matches : false);

  var traj={moon:[],sat:[],prim:[]}, satPeriod=0, satA=0, NOW=0;
  var bodyImg={sat:null,moon:null,earth:null}, bodyData={sat:null,moon:null,earth:null}, DIA={sat:26,moon:40,earth:56};
  // ═══ EDIT MARKER SIZES HERE ═══ radius in px (zoom-independent — they stay this size at any zoom).
  var MARK={depot:2, rocket:2, drone:2};   // depot = gold station · rocket = hopper · drone = the flying ship (kept ~rocket size)
  var texCache={earth:null,moon:null,ek:null,mk:null}, sgbuf={};
  var ctx = canvas.getContext('2d');
  var W=0, H=0, dpr=1;

  // ================= SIMULATION (verbatim from moon3.html) =================
  function keplerPos(a,e,inc,Om,w,nu){
    var p=a*(1-e*e)/(1+e*Math.cos(nu)),x=p*Math.cos(nu),y=p*Math.sin(nu),z=0,c,s,x1,y1,z1;
    c=Math.cos(w);s=Math.sin(w);x1=x*c-y*s;y1=x*s+y*c;x=x1;y=y1;
    c=Math.cos(inc);s=Math.sin(inc);y1=y*c-z*s;z1=y*s+z*c;y=y1;z=z1;
    c=Math.cos(Om);s=Math.sin(Om);x1=x*c-y*s;y1=x*s+y*c;x=x1;y=y1;
    return [x,y,z];
  }
  function trueAnom(M,e){M=((M%TWO)+TWO)%TWO;var E=M,k;for(k=0;k<6;k++)E=E-(E-e*Math.sin(E)-M)/(1-e*Math.cos(E));
    return 2*Math.atan2(Math.sqrt(1+e)*Math.sin(E/2),Math.sqrt(1-e)*Math.cos(E/2));}
  function periodDays(a,mu){return TWO*Math.sqrt(a*a*a/mu)/DAY;}
  // ν from ECCENTRIC anomaly, by the equation of the centre. Unlike trueAnom (which takes mean
  // anomaly and wraps it into one revolution) this is continuous in E and so carries across
  // multiple laps untouched — which is what lets an arc be swept by E instead of by time.
  function nuOfE(E,e){ if(e<1e-9) return E; var b=e/(1+Math.sqrt(1-e*e));
    return E+2*Math.atan2(b*Math.sin(E),1-b*Math.cos(E)); }

  function computeOrbit(){
    var prim=P.primary, R=(prim==='moon'?R_M:R_E), mu=(prim==='moon'?muM:muE);
    satA=R+P.alt; satPeriod=periodDays(satA,mu);
    var Tvis=satPeriod*P.periodMul;
    var N=8000, i,t,mp,pp,sr;
    traj.moon=[];traj.sat=[];traj.prim=[];traj.tel=null;traj.burns=null;   // telemetry + burns are mission-mode only
    for(i=0;i<=N;i++){
      t=P.span*i/N;
      mp=keplerPos(aMoon,eMoon,iMoon,0,0,trueAnom(TWO*t/Tmoon,eMoon));
      pp=(prim==='moon')?mp:[0,0,0];
      sr=keplerPos(satA,P.e,P.inc*DEG,0,0,trueAnom(TWO*t/Tvis,P.e));
      traj.moon.push(mp);traj.prim.push(pp);traj.sat.push([pp[0]+sr[0],pp[1]+sr[1],pp[2]+sr[2]]);
    }
  }
  function computeMission(){
    var r_leo=R_E+P.alt, incT=P.inc*DEG, Nr=Math.max(1,Math.round(P.raise));
    var target=aMoon*(1+eMoon), nLeo=2, nStage=2, kk, rap;
    var r_llo=R_M+P.lloAlt, incL=P.lloInc*DEG, lloMag=P.mag;
    var apoTgt=Math.max(r_leo*4, target-lloMag*r_llo), stageR=STAGE_R;
    function conic(a,e,nu){return keplerPos(a,e,incT,0,0,nu);}
    function elt(rp,ra){return {a:(rp+ra)/2,e:(ra-rp)/(ra+rp)};}
    var arcs=[{a:r_leo,e:0,M0:0,M1:TWO*nLeo,dur:nLeo*periodDays(r_leo,muE)}];
    var Eh=elt(r_leo,stageR); arcs.push({a:Eh.a,e:Eh.e,M0:0,M1:Math.PI,dur:0.5*periodDays(Eh.a,muE)});
    arcs.push({a:stageR,e:0,M0:Math.PI,M1:Math.PI+TWO*nStage+Math.PI,dur:(nStage+0.5)*periodDays(stageR,muE)});
    for(kk=1;kk<=Nr;kk++){rap=stageR*Math.pow(apoTgt/stageR,kk/(Nr+1));var Erk=elt(stageR,rap);
      arcs.push({a:Erk.a,e:Erk.e,M0:0,M1:TWO,dur:periodDays(Erk.a,muE)});}
    var Et=elt(stageR,apoTgt); arcs.push({a:Et.a,e:Et.e,M0:0,M1:Math.PI,dur:0.5*periodDays(Et.a,muE)});
    var sat=[],satTel=[],sumW=0,wk=[],j,tRun=0,nuS,burns=[];                // satTel: telemetry state; burns: impulsive-Δv sample indices (burn flashes)
    var arcMeta=[{ph:'LEO',label:'LEO parking'},{ph:'LEO',label:'Raise to staging'},{ph:'LEO',label:'Staging orbit'}];
    for(kk=1;kk<=Nr;kk++)arcMeta.push({ph:'LEO',label:'Apogee raising'});
    arcMeta.push({ph:'TLI',label:'Trans-lunar injection'});
    for(kk=0;kk<arcs.length;kk++){wk[kk]=Math.sqrt(arcs[kk].dur);sumW+=wk[kk];}
    for(kk=0;kk<arcs.length;kk++){var ar=arcs[kk],st=Math.max(80,Math.round(2600*wk[kk]/sumW)),dt=ar.dur/st,mt=arcMeta[kk];
      if(kk>0)burns.push({i:sat.length,label:(kk===arcs.length-1?'TLI':'Δv')});   // burn at each transfer-arc start (perigee kick); last outbound = TLI
      for(j=0;j<st;j++){nuS=trueAnom(ar.M0+(ar.M1-ar.M0)*j/st,ar.e);sat.push(conic(ar.a,ar.e,nuS));
        satTel.push({ph:mt.ph,label:mt.label,body:'earth',r:ar.a*(1-ar.e*ar.e)/(1+ar.e*Math.cos(nuS)),a:ar.a,e:ar.e,nu:nuS,t:tRun});tRun+=dt;}}
    sat.push(conic(Et.a,Et.e,Math.PI));
    satTel.push({ph:'TLI',label:'Trans-lunar injection',body:'earth',r:Et.a*(1+Et.e),a:Et.a,e:Et.e,nu:Math.PI,t:tRun});
    var arrival=sat.length-1;
    burns.push({i:arrival,label:'LOI'});   // lunar orbit insertion (capture into LLO)
    var T_earth=0; for(kk=0;kk<arcs.length;kk++)T_earth+=arcs[kk].dur;
    var coast=Math.max(0.1,P.coast);
    var T_llo=periodDays(r_llo,muM), coils=Math.max(1,coast*Tmoon/(T_llo*P.periodMul));
    var earthSweep=TWO*T_earth/Tmoon, rate=earthSweep/arrival;
    var llo=Math.max(240,Math.min(16000,Math.round(coast*TWO/rate)));
    var startNu=Math.PI-earthSweep, moon=[],prim=[],all=[],tel=[],i,nu,mp,lc,frac,gi;
    for(i=0;i<=arrival;i++){nu=startNu+rate*i;mp=keplerPos(aMoon,eMoon,iMoon,0,0,nu);moon.push(mp);prim.push([0,0,0]);all.push(sat[i]);tel.push(satTel[i]);}
    var coilDur=coast*Tmoon, dtC=coilDur/Math.max(1,llo);                    // real time in LLO ≈ coast Moon-orbits
    for(i=1;i<=llo;i++){gi=arrival+i;nu=startNu+rate*gi;frac=i/llo;mp=keplerPos(aMoon,eMoon,iMoon,0,0,nu);moon.push(mp);prim.push(mp);tRun+=dtC;
      lc=keplerPos(r_llo,0,incL,0,0,TWO*coils*frac);all.push([mp[0]+lloMag*lc[0],mp[1]+lloMag*lc[1],mp[2]+lloMag*lc[2]]);
      tel.push({ph:'LLO',label:'Low lunar orbit',body:'moon',r:r_llo,a:r_llo,e:0,nu:(TWO*coils*frac)%TWO,t:tRun});}
    if(P.roundTrip){
      var exitPt=all[all.length-1];
      var apoR=Math.max(r_leo*4, Math.hypot(exitPt[0],exitPt[1],exitPt[2]));
      var vx=exitPt[0]/apoR, vy=exitPt[1]/apoR, vz=exitPt[2]/apoR;
      var ax=0, ay=vz, az=-vy, cA=-vx, sA=Math.hypot(ax,ay,az);
      var rot;
      if(sA<1e-9){ rot = cA>0 ? function(p){return [p[0],p[1],p[2]];} : function(p){return [-p[0],-p[1],p[2]];}; }
      else{ ax/=sA; ay/=sA; az/=sA;
        rot=function(p){var d=ax*p[0]+ay*p[1]+az*p[2];
          var kx=ay*p[2]-az*p[1], ky=az*p[0]-ax*p[2], kz=ax*p[1]-ay*p[0];
          return [p[0]*cA+kx*sA+ax*d*(1-cA), p[1]*cA+ky*sA+ay*d*(1-cA), p[2]*cA+kz*sA+az*d*(1-cA)];}; }
      var Er=elt(stageR,apoR), Ed=elt(r_leo,stageR), rarcs=[];
      rarcs.push({a:Er.a,e:Er.e,M0:Math.PI,M1:TWO,dur:0.5*periodDays(Er.a,muE)});
      for(kk=Nr;kk>=1;kk--){rap=stageR*Math.pow(apoTgt/stageR,kk/(Nr+1));var Elk=elt(stageR,rap);
        rarcs.push({a:Elk.a,e:Elk.e,M0:0,M1:TWO,dur:periodDays(Elk.a,muE)});}
      rarcs.push({a:stageR,e:0,M0:0,M1:TWO*nStage+Math.PI,dur:(nStage+0.5)*periodDays(stageR,muE)});
      rarcs.push({a:Ed.a,e:Ed.e,M0:Math.PI,M1:TWO,dur:0.5*periodDays(Ed.a,muE)});
      rarcs.push({a:r_leo,e:0,M0:0,M1:TWO*nLeo,dur:nLeo*periodDays(r_leo,muE)});
      var sumR=0,wr=[],gidx=arrival+llo,j2,pR,nuR;
      var rMeta=[{ph:'TLI',label:'Trans-Earth injection'}];
      for(kk=Nr;kk>=1;kk--)rMeta.push({ph:'LEO',label:'Apogee lowering'});
      rMeta.push({ph:'LEO',label:'Staging orbit'});rMeta.push({ph:'LEO',label:'Descend to LEO'});rMeta.push({ph:'LEO',label:'LEO parking'});
      for(kk=0;kk<rarcs.length;kk++){wr[kk]=Math.sqrt(rarcs[kk].dur);sumR+=wr[kk];}
      for(kk=0;kk<rarcs.length;kk++){var rc=rarcs[kk],stR=Math.max(80,Math.round(2600*wr[kk]/sumR)),dtR=rc.dur/stR,rmt=rMeta[kk];
        burns.push({i:all.length,label:(kk===0?'TEI':'Δv')});   // burn at each return-arc start; first = TEI
        for(j2=0;j2<stR;j2++){nuR=trueAnom(rc.M0+(rc.M1-rc.M0)*j2/stR,rc.e);pR=rot(conic(rc.a,rc.e,nuR));
          gidx++;nu=startNu+rate*gidx;mp=keplerPos(aMoon,eMoon,iMoon,0,0,nu);moon.push(mp);prim.push([0,0,0]);all.push(pR);tRun+=dtR;
          tel.push({ph:rmt.ph,label:rmt.label,body:'earth',r:rc.a*(1-rc.e*rc.e)/(1+rc.e*Math.cos(nuR)),a:rc.a,e:rc.e,nu:nuR,t:tRun});}}
      var lastIdx=moon.length-1, curSweep=rate*lastIdx;
      traj.missionOrbits=curSweep/TWO;
      var padN=Math.round((Math.ceil(curSweep/TWO-1e-6)*TWO-curSweep)/rate);
      var dtP=rate/TWO*Tmoon, padLaps=Math.max(1,Math.round(padN/100)), dLeoAng=TWO*padLaps/padN;   // OTV keeps ORBITING LEO through the wait (schematic lap rate; real speed lives in telemetry). Whole laps → seam matches the start.
      for(i=1;i<=padN;i++){gi=lastIdx+i;nu=startNu+rate*gi;mp=keplerPos(aMoon,eMoon,iMoon,0,0,nu);tRun+=dtP;
        moon.push(mp);prim.push([0,0,0]);all.push(rot(conic(r_leo,0,dLeoAng*i)));
        tel.push({ph:'LEO',label:'LEO parking',body:'earth',r:r_leo,a:r_leo,e:0,nu:dLeoAng*i,t:tRun});}
    }
    traj.moon=moon;traj.prim=prim;traj.sat=all;traj.tel=tel;traj.burns=burns;
    traj.loopOrbits=rate>0?rate*(moon.length-1)/TWO:0;
    if(!P.roundTrip)traj.missionOrbits=traj.loopOrbits;
    traj.spd=rate>0?(TWO/Tmoon)/rate:80;
    traj.rate=rate;
    var cum=[0],ci,_dx,_dy,_dz;
    for(ci=1;ci<all.length;ci++){_dx=all[ci][0]-all[ci-1][0];_dy=all[ci][1]-all[ci-1][1];_dz=all[ci][2]-all[ci-1][2];cum[ci]=cum[ci-1]+Math.sqrt(_dx*_dx+_dy*_dy+_dz*_dz);}
    traj.cum=cum;
    traj.escW=buildEscW(tel,prim);   // escort Earth↔Moon anchor blend (see escortPos)
    traj.orbitTags=buildOrbitTags(tel,moon);   // phase tags anchored on the arcs (see orbitLabels)
  }
  // One label per mission orbit, anchored mid-arc: scan the per-sample phase (tel[i].ph) into contiguous runs,
  // keep the LONGEST run of each kind (so parking/staging/return-LEO collapse to one 'LEO'), and split the two
  // TLI runs into outbound 'TLI' and return 'TEI' via the telemetry label. Plus a 'Moon's orbit' tag out at the
  // Moon's apogee (the least-crowded point on the big ellipse). Anchors are sample indices → projected each frame.
  function buildOrbitTags(tel,moon){
    if(!tel||!tel.length) return [];
    var runs=[],i,cur=null,NAME={LEO:'LEO',GTO:'GTO',GEO:'GEO',TLI:'TLI',LLO:'LLO',TEI:'TEI'},PH={LEO:'LEO',GTO:'GTO',GEO:'GEO',TLI:'TLI',LLO:'LLO',TEI:'TLI'};
    for(i=0;i<tel.length;i++){var t=tel[i],ph=t&&t.ph,key=ph==='TLI'?(/Earth/.test(t.label||'')?'TEI':'TLI'):ph;
      if(!cur||cur.key!==key){cur={key:key,a:i,b:i};runs.push(cur);}else cur.b=i;}
    var best={};runs.forEach(function(r){var len=r.b-r.a;if(NAME[r.key]&&(!best[r.key]||len>best[r.key].len))best[r.key]={a:r.a,b:r.b,len:len};});
    var tags=[];Object.keys(best).forEach(function(key){var r=best[key];tags.push({i:(r.a+r.b)>>1,text:NAME[key],ph:PH[key],body:'sat'});});
    if(moon&&moon.length&&!traj.hideMoon){var mi=0,md=-1;for(i=0;i<moon.length;i+=8){var m=moon[i],d=m[0]*m[0]+m[1]*m[1]+m[2]*m[2];if(d>md){md=d;mi=i;}}
      tags.push({i:mi,text:"Moon's orbit",ph:'MOON',body:'moon'});}
    return tags;
  }
  // Per-sample "moon-ness" weight for the escort transform. 1 on the Moon-anchored coil (prim≠0). 0 everywhere
  // Earth-anchored EXCEPT the trans-lunar / trans-Earth transfer arcs (ph==='TLI'), where it ramps LINEARLY to 1 at
  // the coil-adjacent end (LOI / TEI) and 0 at the Earth end. That confines the Moon-targeting correction to the
  // actual transfer: escortPos hands the transfer smoothly from the flat-rotation frame (pivoting about the shared
  // Earth launch) onto the TRUE Moon foff samples ahead, closing the ~40,000 km coil seam — while LEO/staging stay
  // pure R_fa(s), so all escorts' circular LEO rings still map onto each other and overlap (w must NOT touch LEO).
  function buildEscW(tel,prim){
    var n=prim.length,mn=new Array(n),w=new Array(n),i,p;
    for(i=0;i<n;i++){p=prim[i];mn[i]=!!(p[0]||p[1]||p[2]);}
    i=0;
    while(i<n){
      if(mn[i]){w[i]=1;i++;continue;}                                   // coil → full Moon anchor
      if(!(tel[i]&&tel[i].ph==='TLI')){w[i]=0;i++;continue;}            // LEO / parking / staging → stay put
      var a=i;while(i<n&&!mn[i]&&tel[i]&&tel[i].ph==='TLI')i++;var b=i-1,len=(b-a)||1,   // transfer run [a..b]
          mL=a>0&&mn[a-1],mR=b<n-1&&mn[b+1],k;                          // coil adjacent on left (TEI) / right (TLI)?
      for(k=a;k<=b;k++){
        w[k]= (mR&&!mL)? (k-a)/len                                      // outbound TLI: 0 at staging → 1 at LOI
            : (mL&&!mR)? (b-k)/len                                      // return TEI:   1 at coil exit → 0 at LEO
            : (mL&&mR) ? 1-Math.min(k-a,b-k)/(len/2)
            : 0;                                                        // transfer touching no coil → no correction
      }
    }
    return w;
  }
  // ================= DESTINATIONS MODE =================
  // The "Where we go" strip: ONE destination at a time (LEO · GTO · GEO · Lunar), each its own
  // short mission out of the same LEO parking orbit. Switch with setConfig({P:{dest:'geo'},recompute:true}).
  //
  // NOT TO SCALE. Every drawn sample is pushed through remap() (see RMAP up top), so the four
  // destinations are spaced for looks rather than truth. The TRUE conic sample is kept alongside
  // in traj.satTrue, and traj.tel carries the real elements — telemetry() reads those, so a host
  // readout still reports honest altitude / speed / period while the picture stays legible.
  //
  // Argument of perigee is pinned to π for every arc, so every apogee points +x: the strip reads
  // left (Earth) to right (destination). Each arc therefore starts and ends ON the x-axis, at a
  // perigee or an apogee, so consecutive arcs hand over at a shared point with no seam.
  //
  // INCLINATION IS 0 ON EVERY ARC, and that is not laziness — read this before changing one.
  // The projector shows an orbit from above its plane when inc + S.tilt < 90° and from BELOW
  // when inc + S.tilt > 90°, which flips its apparent direction of travel on screen. GEO has
  // to be equatorial (0° is what makes it geostationary), so the moment any other arc is
  // inclined past 90° − tilt, the GTO→GEO handoff appears to reverse even though both orbits
  // are prograde. A shallow strip wants a high tilt, which leaves almost no room. Coplanar
  // sidesteps the whole thing: every orbit circulates the same way at any tilt, and the set
  // reads as one clean nest of ellipses sharing an apse line. Inclining these needs
  // inc + S.tilt < 90° for ALL of them, host tilt included.
  var DEST_ARCS={
    leo:[{k:'leo',inc:0,laps:3,  ph:'LEO',label:'Low Earth orbit',           w:1.0}],
    gto:[{k:'leo',inc:0,laps:2,  ph:'LEO',label:'LEO parking',               w:0.9},
         {k:'gto',inc:0,laps:2,  ph:'GTO',label:'Geostationary transfer orbit',w:2.2}],
    geo:[{k:'leo',inc:0,laps:2,  ph:'LEO',label:'LEO parking',               w:0.8},
         {k:'gto',inc:0,laps:1.5,ph:'GTO',label:'Transfer to GEO',           w:2.4},
         {k:'geo',inc:0,laps:1.5,ph:'GEO',label:'Geostationary orbit',       w:1.6}],
    tli:[{k:'leo',inc:0,laps:2,  ph:'LEO',label:'LEO parking',               w:0.8},
         {k:'tli',inc:0,half:1,  ph:'TLI',label:'Trans-lunar injection',     w:2.6}],
    // The site strip. ONE unbroken outward journey through all four destinations, in the order
    // the cards list them. Every arc begins where the last ended — see the x-axis note above —
    // so there is no transition between destinations to smooth over; there is no transition.
    //   LEO  ends   at (-r_leo, 0)  ·  GTO  starts at its perigee, (-r_leo, 0)
    //   GTO  ends   at (+R_GEO, 0)  ·  GEO  starts at (+R_GEO, 0)
    //   GEO  ends   at (-R_GEO, 0)  ·  lun  starts at its perigee, (-R_GEO, 0)
    // The lunar leg therefore departs GEO rather than the parking orbit, which is NOT how a real
    // trans-lunar injection flies. That is a deliberate trade: this is a brand graphic, and an
    // unbroken path that reads outward beats a physically sited burn that has to cut away first.
    // 1.5 laps on the ellipses (not a half arc) traces the whole shape and still finishes at the
    // apogee, so the vehicle comes to rest at the far right.
    // w is a DWELL multiplier now, not a share of the clock: 1 everywhere means one even pace
    // from launch to the Moon, with no change of speed anywhere, least of all at a weld.
    tour:[{k:'leo',inc:0,laps:2,  ph:'LEO',label:'LEO',                       w:1},
          {k:'gto',inc:0,laps:1.5,ph:'GTO',label:'Transfer to GEO',           w:1},
          {k:'geo',inc:0,laps:2,  ph:'GEO',label:'Geostationary orbit',       w:1},
          // Back down the transfer ellipse before leaving for the Moon. Two reasons, and the
          // cosmetic one is the stronger: a trans-lunar burn out of GEO starts from 5 R_E drawn,
          // which is a HIGH perigee, and a high perigee is what makes an ellipse look round —
          // departing GEO drew the lunar orbit at a width:height of 0.78, barely different from
          // GTO's 0.82. Dropping back to LEO first takes it to roughly 0.3: a long thin sliver
          // that finally reads as going somewhere far. It is also where a real TLI burns from.
          // Costs no new line on screen — it retraces the GTO ellipse already drawn.
          // Retraced apogee→perigee, so it is the SAME ellipse as the climb and adds no new
          // line — which is why it reads as coming back down rather than as another orbit. The
          // whole journey therefore runs LEO · GTO · GEO · GTO · LEO · TLI, and the cards light
          // out and back before the vehicle leaves.
          {k:'gto',inc:0,m0:1,half:1,ph:'GTO',label:'Transfer back to LEO',   w:1},
          {k:'leo',inc:0,laps:1,  ph:'LEO',label:'LEO',                       w:1},
          // ONE lap: ν sweeps 0→2π, so the whole ellipse is drawn and the run ENDS BACK AT
          // PERIGEE — out to lunar distance and home again, coming to rest beside Earth. That
          // point is also exactly where the first LEO arc begins, (-6821,0), so the tour is a
          // closed ring: flip the host to cycle:true and it will loop forever with the loop point
          // no more visible than any other weld. Take it to 1.5 to finish at apogee instead,
          // parked out at the right edge, which no longer closes.
          {k:'tli',inc:0,laps:1,  ph:'TLI',label:'Trans-lunar injection',     w:1}]
  };
  function computeDestination(){
    var dest=DEST_ARCS[P.dest]?P.dest:'leo', spec=DEST_ARCS[dest], W_ARG=Math.PI;
    var r_leo=R_E+(P.alt||400);
    RMAP[1][0]=r_leo;   // the parking anchor tracks the altitude actually flown, so the drawn LEO ring holds its RMAP radius whatever P.alt is
    function elt(rp,ra){return {a:(rp+ra)/2,e:(ra-rp)/(ra+rp)};}
    var SHAPE={leo:{a:r_leo,e:0}, gto:elt(r_leo,R_GEO), geo:{a:R_GEO,e:0},
               tli:elt(r_leo,R_TLI),            // lunar ellipse out of the parking orbit (standalone 'tli' run)
               lun:elt(R_GEO,R_TLI)};           // …and out of GEO, so it can chain off the end of the climb
    // SAMPLED BY EQUAL DRAWN ARC LENGTH, not by equal time. head advances uniformly through this
    // array, so samples-per-second is constant and screen speed is simply pixels-per-sample —
    // which makes the spacing of these samples the single thing that governs BOTH how smooth the
    // curve is and how fast the vehicle appears to move. Spacing them by time got both wrong:
    //   • Resolution. Time-uniform sampling crowds points where the vehicle lingers, near apogee,
    //     and starves the perigee pass, where ν races while M crawls. On the lunar ellipse
    //     (e=0.967) that left 76° of arc as ONE 44px chord, immediately beside Earth.
    //   • Pacing. Each arc's share was an arbitrary weight, so pixels-per-sample jumped at the
    //     welds: 0.38 → 2.43 at the GTO→GEO handover, a 6× lurch right at apogee.
    // Equal length per sample fixes both at once: the curve resolves evenly everywhere, and the
    // vehicle holds one steady pace across every join. The cost is that motion is no longer
    // Keplerian — it no longer speeds up at perigee — which is the right trade for a brand graphic
    // whose whole job is to read smoothly. tel[].t still carries true elapsed time, so the readout
    // stays honest. `w` survives as a DWELL multiplier: >1 spends more samples per unit length, so
    // that arc plays slower. Leave it at 1 for an even crawl.
    //
    // Pass 1 sweeps each arc densely in E to measure its drawn length. E0/E1 are the arcs' M0/M1,
    // which are always multiples of π — and at a multiple of π, E and M coincide exactly, so the
    // arc endpoints are identical either way and every weld still lands on a shared point.
    // Lengths are measured in SCREEN space, not world space. The projector flattens y by
    // cos(tilt) — 0.34 at the shallow angle this strip uses — so a round orbit loses far more
    // length on screen than the long flat lunar ellipse does. Measuring in world units therefore
    // hands the circles too many samples for the pixels they actually cover, and the even pace
    // comes apart again between arcs. Mirrors the projector: screen dy = dy·cos − dz·sin.
    // (It reads S.tilt at compute time, so a tilt change wants a recompute to re-even the spacing.)
    var N=4000, i, j, k, arcs=[], DN=1200, sumWL=0,
        CT=Math.cos(S.tilt*DEG), ST_=Math.sin(S.tilt*DEG);
    for(i=0;i<spec.length;i++){
      var A0=spec[i], sh0=SHAPE[A0.k], inc0=A0.inc*DEG,
          Ma=(A0.m0!=null?A0.m0*Math.PI:((A0.k==='geo')?Math.PI:0)),          // m0 in HALF-TURNS: m0:1 starts an arc at apogee, so it descends instead of climbing. A circle at w=π is at +x when ν=π → picks up exactly where the GTO apogee left off
          Mb=Ma+(A0.half?Math.PI:TWO*A0.laps),
          Es=[], cum=[], L=0, prev=null, pk, Ek, dx, dy;
      for(k=0;k<=DN;k++){
        Ek=Ma+(Mb-Ma)*k/DN;
        pk=remap(keplerPos(sh0.a,sh0.e,inc0,0,W_ARG,nuOfE(Ek,sh0.e)));
        if(prev){dx=pk[0]-prev[0];dy=(pk[1]-prev[1])*CT-(pk[2]-prev[2])*ST_;L+=Math.sqrt(dx*dx+dy*dy);}
        Es.push(Ek); cum.push(L); prev=pk; }
      arcs.push({A:A0,sh:sh0,inc:inc0,M0:Ma,M1:Mb,Es:Es,cum:cum,L:L,wl:L});   // samples are allocated by LENGTH alone: resolution should not depend on a pacing dial
      sumWL+=arcs[i].wl; }
    // Pass 2 resamples each arc at equal length along what is actually drawn.
    var sTrue=[], tel=[], burns=[], wArr=[], tRun=0;
    for(i=0;i<arcs.length;i++){
      var ar=arcs[i], A=ar.A, sh=ar.sh,
          st=Math.max(60,Math.round(N*ar.wl/sumWL)),
          dur=periodDays(sh.a,muE)*(A.half?0.5:A.laps),                      // REAL duration → telemetry t only; screen pacing is the sample spacing above
          q=0, E, nu, target, c0, c1, f, aw=(A.w==null?1:A.w);
      if(i>0)burns.push({i:sTrue.length,label:A.ph});
      // Intermediate arcs stop one sample SHORT of their end: the next arc starts on exactly that
      // point, so skipping it is what makes the weld seamless rather than doubled. The LAST arc has
      // no successor, so it must include its endpoint, or the path stops short of where it was
      // aimed — and if the spec closes into a ring, that endpoint is the first sample of the run,
      // so including it is also what shuts the loop.
      for(j=0;j<st+(i===arcs.length-1?1:0);j++){
        target=ar.L*j/st;
        while(q<ar.cum.length-2 && ar.cum[q+1]<target) q++;
        c0=ar.cum[q]; c1=ar.cum[q+1]; f=(c1>c0)?(target-c0)/(c1-c0):0; if(f>1)f=1;
        E=ar.Es[q]+(ar.Es[q+1]-ar.Es[q])*f;                                  // interpolate the PARAMETER, then re-evaluate the conic, so every sample sits exactly on the orbit
        nu=nuOfE(E,sh.e);
        sTrue.push(keplerPos(sh.a,sh.e,ar.inc,0,W_ARG,nu));
        wArr.push(aw);
        tel.push({ph:A.ph,label:A.label,body:'earth',r:sh.a*(1-sh.e*sh.e)/(1+sh.e*Math.cos(nu)),a:sh.a,e:sh.e,nu:nu,
                  t:tRun+(E-sh.e*Math.sin(E)-ar.M0)/(ar.M1-ar.M0)*dur});}    // M = E − e·sin E, and M0 == ar.M0 because ar.M0 is a multiple of π
      tRun+=dur;}
    var moonPt=remap([R_TLI,0,0]), drawn=[], moon=[], prim=[];                // the lunar arc ends exactly here, so the Moon sits on its apogee
    for(i=0;i<sTrue.length;i++){drawn.push(remap(sTrue[i]));moon.push(moonPt);prim.push([0,0,0]);}
    // SCREEN PACING, kept separate from sample spacing. The samples above are evenly spaced, so
    // stepping one per tick would move the vehicle at a dead constant speed — and that reads as
    // mechanical, because an orbit visibly accelerates into the body it is falling around. So head
    // is advanced through a progress table instead: each sample is given a slice of screen time of
    // ds / v^SPD_EXP, with v the true orbital speed from vis-viva. Spacing now governs resolution
    // only, and this governs speed only; conflating the two is what forced one to be wrong.
    // SPD_EXP compresses the dynamic range. 1 is the real profile — on the lunar ellipse that is
    // 60:1 between perigee and apogee, violent enough to be useless and it eats the whole clock.
    // 0 is constant speed. 0.5 keeps the SHAPE of real motion at about 8:1.
    // It also settles the burns. Speed genuinely steps at a burn, because that is what a burn is,
    // but the step is now the physical ratio raised to SPD_EXP: GTO apogee into GEO is a real 1.9×,
    // which lands at 1.4× on screen. Pacing each arc by an arbitrary weight made that join a 6×
    // lurch, which is the step that was visible — far larger than the burn it was standing in for.
    // A's w survives here as a dwell multiplier, affecting time only, never resolution.
    var SPD_EXP=0.5, SMOOTH=40, dts=[0], sm=[0], prog=[0], acc=0, vA, dsx, dsy, j2, a2, b2, w2;
    for(i=1;i<drawn.length;i++){
      dsx=drawn[i][0]-drawn[i-1][0];
      dsy=(drawn[i][1]-drawn[i-1][1])*CT-(drawn[i][2]-drawn[i-1][2])*ST_;
      vA=Math.sqrt(Math.max(1e-9,muE*(2/tel[i].r-1/tel[i].a)));
      dts.push(Math.sqrt(dsx*dsx+dsy*dsy)/Math.pow(vA,SPD_EXP)*wArr[i]); }
    // A burn is instantaneous, so the speed either side of one genuinely steps — honest, but it
    // lands as a jolt in the middle of a glide. Blurring the time slices over a short window turns
    // each step into a quick ramp: the vehicle is seen to GATHER speed through the burn instead of
    // changing it between two frames. The window spans a couple of percent of the run, so it never
    // smears the shape of the orbital motion itself, only the discontinuities in it.
    for(i=1;i<dts.length;i++){ a2=Math.max(1,i-SMOOTH); b2=Math.min(dts.length-1,i+SMOOTH); w2=0;
      for(j2=a2;j2<=b2;j2++) w2+=dts[j2];
      sm.push(w2/(b2-a2+1)); }
    for(i=1;i<sm.length;i++){ acc+=sm[i]; prog.push(acc); }
    if(acc>0)for(i=0;i<prog.length;i++)prog[i]/=acc;
    traj.prog=prog;
    traj.sat=drawn; traj.satTrue=sTrue; traj.tel=tel; traj.moon=moon; traj.prim=prim; traj.burns=burns;
    traj.hideMoon=true;                                                       // no Moon in this mode: the strip draws ORBITS, and a body parked at the apogee just reads as scenery
    traj.orbitTags=buildOrbitTags(tel,moon);
    traj.escW=null; traj.cum=null; traj.rate=0; traj.spd=1; traj.loopOrbits=0; traj.missionOrbits=0;
    var last=SHAPE[spec[spec.length-1].k]; satA=last.a; satPeriod=periodDays(last.a,muE);
    // FIXED framing, identical for every destination: the camera must not jump as the strip
    // cycles, so Earth holds its spot and only the orbit changes. The bounds are the union over
    // ALL runs, not the widest single one. The lunar apogee sets the right edge. The LEFT edge
    // is set by GEO, not by any perigee: the transfer ellipses have their perigee at the LEO
    // radius and hang off to +x, but the GEO circle is centred on EARTH, so it reaches a full
    // radius to the left. Framing on the lunar run alone clips a third of GEO off the canvas.
    var xR=rmap(R_TLI), xL=-rmap(R_GEO);
    traj.C=[(xR+xL)/2,0,0];
    traj.rMax=(xR-xL)/2;
    traj.fixedFrame=true;
  }

  function computeFraming(){
    var n=traj.sat.length,i,cx=0,cy=0,cz=0,acc=[];
    for(i=0;i<n;i++)acc.push(satPlot(i));
    if(!traj.hideMoon)for(i=0;i<traj.moon.length;i++)acc.push(traj.moon[i]);
    acc.push([0,0,0]);
    n=acc.length;
    for(i=0;i<n;i++){cx+=acc[i][0];cy+=acc[i][1];cz+=acc[i][2];}
    cx/=n;cy/=n;cz/=n;
    var rm=1,dx,dy,dz,d;
    for(i=0;i<n;i++){dx=acc[i][0]-cx;dy=acc[i][1]-cy;dz=acc[i][2]-cz;d=Math.sqrt(dx*dx+dy*dy+dz*dz);if(d>rm)rm=d;}
    traj.C=[cx,cy,cz];traj.rMax=rm;
  }
  function compute(){ traj.hideMoon=false; traj.satTrue=null; traj.fixedFrame=false; traj.prog=null;
    if(P.mode==='dest')computeDestination(); else if(P.mode==='mission')computeMission(); else computeOrbit();
    if(!traj.fixedFrame)computeFraming(); }
  function lastHead(){return traj.sat.length-1;}
  // Screen progress 0..1 → sample index, for modes that pace by a progress table rather than by
  // counting samples. Without one, head is just a fraction of the sample count.
  function progAt(f){ var pr=traj.prog, lo=0, hi=pr.length-1, mid;
    if(f<=0)return 0; if(f>=1)return hi;
    while(lo<hi-1){ mid=(lo+hi)>>1; if(pr[mid]<=f)lo=mid; else hi=mid; }
    return lo; }

  // ================= PROJECTION / STYLE =================
  function hexRGB(h){h=(h||'#000000').replace('#','');if(h.length===3)h=h[0]+h[0]+h[1]+h[1]+h[2]+h[2];
    return parseInt(h.slice(0,2),16)+','+parseInt(h.slice(2,4),16)+','+parseInt(h.slice(4,6),16);}
  function projector(W,H,phi){
    var tl=S.tilt*DEG,ct=Math.cos(tl),st=Math.sin(tl),cph=Math.cos(phi),sph=Math.sin(phi);
    var C=traj.C||[0,0,0], rMax=traj.rMax||aMoon;
    var SC=Math.min(W,H)*0.5/(rMax*1.14)*zoom, cx=W*cxFrac+panX, cy=H*cyFrac+panY;
    return function(pt){var X=pt[0]-C[0],Y=pt[1]-C[1],Z=pt[2]-C[2];
      var x=X*cph-Y*sph,y=X*sph+Y*cph,z=Z,yv=y*ct-z*st,zv=y*st+z*ct;return [cx+x*SC,cy-yv*SC,zv];};
  }
  function satPlot(i){if(P.mode==='mission'||P.mode==='dest')return traj.sat[i];var s=traj.sat[i],p=traj.prim[i],m=P.mag;return [p[0]+m*(s[0]-p[0]),p[1]+m*(s[1]-p[1]),p[2]+m*(s[2]-p[2])];}
  // Escort = the base OTV mission launched foff samples earlier, re-timed to rendezvous with the REAL Moon.
  // Every sample uses ONE formula:   pos = R_fa(s) + w·(moon[idx+foff] − R_fa(moon[idx]))
  //   • R_fa(s)                     the base path flat-rotated by the epoch angle fa (pivots about Earth → convoy fan)
  //   • moon[idx+foff] − R_fa(moon[idx])   the exact-vs-flat-rotation Moon discrepancy (the Moon's orbit is inclined
  //                                 + eccentric, so a flat Z-rotation can't reach the true Moon foff samples ahead)
  //   • w = traj.escW[idx]          moon-ness: 1 on the coil (full rendezvous), ramping to 0 out at the Earth launch.
  // At w=1 this reduces to  moon[idx+foff] + R_fa(s − moon[idx])  — the coil sits exactly on the real Moon; the ramp
  // carries that targeting correction back along the transfer so coil and transfer join seamlessly (was a ~40,000 km
  // hard jump when the Moon-anchor switched on/off abruptly at LOI/TEI).
  function escortPos(idx,foff,ca,sa,total){
    var s=traj.sat[idx],mo=traj.moon[idx],mf=traj.moon[(idx+foff)%total],w=traj.escW?traj.escW[idx]:1;
    var rsx=s[0]*ca-s[1]*sa, rsy=s[0]*sa+s[1]*ca,               // R_fa(s)
        rmx=mo[0]*ca-mo[1]*sa, rmy=mo[0]*sa+mo[1]*ca;           // R_fa(moon[idx])
    return [rsx+w*(mf[0]-rmx), rsy+w*(mf[1]-rmy), s[2]+w*(mf[2]-mo[2])];}

  // ================= BODY ART =================
  function bscale(){ return bscaleVal; }
  function skf(W,H){return Math.max(0.6,Math.min(W,H)/760);}
  function dot(c,x,y,r,hex,blur){c.fillStyle=hex;c.shadowColor=hex;c.shadowBlur=blur;c.beginPath();c.arc(x,y,r,0,7);c.fill();c.shadowBlur=0;}
  function twinkleDot(c,x,y,r,core,body,blur){if(blur>0){c.save();c.shadowColor=body;c.shadowBlur=blur;c.fillStyle=body;c.beginPath();c.arc(x,y,r*0.9,0,7);c.fill();c.restore();}
    var g=c.createRadialGradient(x-r*0.32,y-r*0.36,r*0.08,x,y,r);g.addColorStop(0,core);g.addColorStop(0.55,body);g.addColorStop(1,body);
    c.fillStyle=g;c.beginPath();c.arc(x,y,r,0,7);c.fill();}
  function mulberry(a){return function(){a|=0;a=a+0x6D2B79F5|0;var t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
  function hexArr(h){h=(h||'#888888').replace('#','');if(h.length===3)h=h[0]+h[0]+h[1]+h[1]+h[2]+h[2];return[parseInt(h.slice(0,2),16),parseInt(h.slice(2,4),16),parseInt(h.slice(4,6),16)];}
  function cl255(v){return v<0?0:v>255?255:v|0;}
  function shade(a,f){return f>=0?[cl255(a[0]+(255-a[0])*f),cl255(a[1]+(255-a[1])*f),cl255(a[2]+(255-a[2])*f)]:[cl255(a[0]*(1+f)),cl255(a[1]*(1+f)),cl255(a[2]*(1+f))];}
  function rgbs(a){return'rgb('+a[0]+','+a[1]+','+a[2]+')';}
  function rgba(a,al){return'rgba('+a[0]+','+a[1]+','+a[2]+','+al+')';}
  function newTex(){var cv=document.createElement('canvas');cv.width=512;cv.height=256;return cv;}
  function wrapEll(g,cx,cy,rx,ry,fill,W){for(var d=-1;d<=1;d++){g.save();g.translate(cx+d*W,cy);g.beginPath();g.ellipse(0,0,rx,ry,0,0,7);g.fillStyle=fill;g.fill();g.restore();}}
  function buildEarthTex(base){var cv=newTex(),W=cv.width,H=cv.height,g=cv.getContext('2d'),b=hexArr(base);
    var og=g.createLinearGradient(0,0,0,H);og.addColorStop(0,rgbs(shade(b,-0.35)));og.addColorStop(0.5,rgbs(shade(b,0.06)));og.addColorStop(1,rgbs(shade(b,-0.4)));
    g.fillStyle=og;g.fillRect(0,0,W,H);
    var rnd=mulberry(1337),land=[63,125,58],land2=[92,154,74],coast=[183,160,97],i,j,blobs=[];
    for(i=0;i<7;i++){var ccx=rnd()*W,ccy=40+rnd()*(H-80),parts=3+((rnd()*4)|0),spread=22+rnd()*42;
      for(j=0;j<parts;j++){var ox=(rnd()-0.5)*spread*2,oy=(rnd()-0.5)*spread,rx=15+rnd()*30,ry=10+rnd()*20,r2=rnd();
        wrapEll(g,ccx+ox,ccy+oy,rx,ry,rgbs(r2<0.28?coast:(r2<0.62?land2:land)),W);
        if(r2>=0.28)blobs.push([ccx+ox,ccy+oy,rx*0.8,ry*0.8]);}}
    var top=g.createLinearGradient(0,0,0,H*0.15);top.addColorStop(0,'rgba(255,255,255,0.95)');top.addColorStop(1,'rgba(255,255,255,0)');g.fillStyle=top;g.fillRect(0,0,W,H*0.15);
    var bot=g.createLinearGradient(0,H,0,H*0.85);bot.addColorStop(0,'rgba(255,255,255,0.95)');bot.addColorStop(1,'rgba(255,255,255,0)');g.fillStyle=bot;g.fillRect(0,H*0.85,W,H*0.15);
    for(i=0;i<15;i++){var clx=rnd()*W,cly=rnd()*H,cw=20+rnd()*60,ch=6+rnd()*13,a=(0.10+rnd()*0.20).toFixed(3);wrapEll(g,clx,cly,cw,ch,'rgba(255,255,255,'+a+')',W);}
    var lc=newTex(),lg=lc.getContext('2d');
    for(i=0;i<blobs.length;i++){var B=blobs[i],n=26+((rnd()*34)|0);
      for(j=0;j<n;j++){var a2=rnd()*6.28,rr=Math.sqrt(rnd()),lx=B[0]+Math.cos(a2)*B[2]*rr,ly=B[1]+Math.sin(a2)*B[3]*rr,al=(0.6+rnd()*0.4).toFixed(2);
        for(var dd=-1;dd<=1;dd++){lg.beginPath();lg.arc(lx+dd*W,ly,rnd()*0.6+0.4,0,7);lg.fillStyle='rgba(255,216,150,'+al+')';lg.fill();}}}
    return {cv:cv,lights:lc};}
  function buildMoonTex(base){var cv=newTex(),W=cv.width,H=cv.height,g=cv.getContext('2d'),b=hexArr(base);
    var og=g.createLinearGradient(0,0,0,H);og.addColorStop(0,rgbs(shade(b,-0.18)));og.addColorStop(0.5,rgbs(shade(b,0.07)));og.addColorStop(1,rgbs(shade(b,-0.2)));
    g.fillStyle=og;g.fillRect(0,0,W,H);
    var rnd=mulberry(9021),i,d;
    for(i=0;i<6;i++){var mx=rnd()*W,my=30+rnd()*(H-60),rx=26+rnd()*44,ry=18+rnd()*28;wrapEll(g,mx,my,rx,ry,rgba(shade(b,-0.3),0.5),W);}
    for(i=0;i<44;i++){var cx=rnd()*W,cy=rnd()*H,r=2+rnd()*8;for(d=-1;d<=1;d++){var px=cx+d*W;
      g.beginPath();g.arc(px,cy,r,0,7);g.fillStyle=rgbs(shade(b,0.12));g.fill();
      g.beginPath();g.arc(px,cy,r*0.78,0,7);g.fillStyle=rgbs(shade(b,-0.16));g.fill();
      g.beginPath();g.arc(px-r*0.18,cy-r*0.18,r*0.5,0,7);g.fillStyle=rgbs(shade(b,0.05));g.fill();}}
    return {cv:cv,lights:null};}
  function texData(cv){return cv.getContext('2d').getImageData(0,0,cv.width,cv.height);}
  var imgTexCache={};   // equirectangular body photo → ImageData for shadedGlobe sphere-mapping; cached per image src
  function imgTex(which,im){var e=imgTexCache[which];if(!e||e.src!==im.src){var cv=document.createElement('canvas');cv.width=im.naturalWidth;cv.height=im.naturalHeight;cv.getContext('2d').drawImage(im,0,0);e={src:im.src,day:texData(cv),lights:null};imgTexCache[which]=e;}return e;}
  function SGBUF(d){var b=sgbuf[d];if(!b){var cv=document.createElement('canvas');cv.width=d;cv.height=d;b={cv:cv,ctx:cv.getContext('2d')};sgbuf[d]=b;}return b;}
  function earthTex(){if(texCache.ek!==S.earth){var t=buildEarthTex(S.earth);texCache.earth={day:texData(t.cv),lights:texData(t.lights)};texCache.ek=S.earth;}return texCache.earth;}
  function moonTex(){if(texCache.mk!==S.moon){var t=buildMoonTex(S.moon);texCache.moon={day:texData(t.cv),lights:null};texCache.mk=S.moon;}return texCache.moon;}
  // Lambertian day-side gradient with a soft terminator: brightness follows cos(incidence) across the lit
  // hemisphere (bright at sub-solar, fading toward the terminator) rather than flat-lit day + a narrow edge —
  // the physically-truer look, matching how GMAT renders the Moon. lam = surface-normal · sun, in [-1,1].
  function litFrac(lam){var w=0.16, lit=lam<=-w?0:lam>=w?1:0.5+0.5*lam/w, cs=lam<0?0:lam; return lit*(0.30+0.70*Math.pow(cs,0.72));}
  function shadedGlobe(c,x,y,R,dayD,lightsD,rot,sCam,ambient,flat){
    var d=Math.max(4,Math.ceil(2*R)),buf=SGBUF(d),bx=buf.ctx,img=bx.createImageData(d,d),data=img.data;
    var tw=dayD.width,th=dayD.height,td=dayD.data,ld=lightsD?lightsD.data:null;
    var frac=((rot%1)+1)%1,sr=sCam[0],su=sCam[1],sv=sCam[2],px,py,o;
    for(py=0;py<d;py++){var nyd=(py+0.5-R)/R;
      for(px=0;px<d;px++){var nx=(px+0.5-R)/R,r2=nx*nx+nyd*nyd;o=(py*d+px)*4;
        if(r2>1){data[o+3]=0;continue;}
        var nz=Math.sqrt(1-r2);                                          // sphere normal toward the viewer
        var v=0.5+Math.asin(nyd)/Math.PI;                                // true latitude → poles converge to points (no polar smear)
        var u=(0.5+Math.atan2(nx,nz)/6.2831853+frac)%1;if(u<0)u+=1;      // true longitude → foreshortens toward the limb
        var tx=(u*tw)|0,ty=(v*th)|0;if(ty<0)ty=0;if(ty>=th)ty=th-1;if(tx>=tw)tx=tw-1;var to=(ty*tw+tx)*4;
        var br,tf;
        if(flat){br=1-0.32*r2;}
        else{var lam=nx*sr+(-nyd)*su+nz*sv;tf=litFrac(lam);br=ambient+(1-ambient)*tf;}
        data[o]=td[to]*br;data[o+1]=td[to+1]*br;data[o+2]=td[to+2]*br;data[o+3]=255;
        if(ld&&!flat){var la=ld[to+3];if(la>0){var ad=(la/255)*(0.45+0.55*(1-tf));
          data[o]=cl255(data[o]+ld[to]*ad);data[o+1]=cl255(data[o+1]+ld[to+1]*ad);data[o+2]=cl255(data[o+2]+ld[to+2]*ad);}}
      }}
    bx.putImageData(img,0,0);
    c.save();c.beginPath();c.arc(x,y,R,0,7);c.clip();c.drawImage(buf.cv,x-R,y-R);c.restore();}
  function drawGlobe(c,x,y,R,day,lights,rot,isEarth,hex,blur,sCam,flat){
    shadedGlobe(c,x,y,R,day,lights,rot,sCam,isEarth?0.05:0.015,flat);}
  // A full-disc photo is ALREADY an orthographic view of the sphere, so pixel↔normal is 1:1 — no texture
  // mapping needed. Sample the photo directly and light it by the true normal, giving a real terminator/phase.
  // (This is how the Moon gets sunlight without an equirectangular map.)
  function shadedDisc(c,x,y,R,dayD,sCam,ambient,flat){
    var d=Math.max(4,Math.ceil(2*R)),buf=SGBUF(d),bx=buf.ctx,img=bx.createImageData(d,d),data=img.data;
    var tw=dayD.width,th=dayD.height,td=dayD.data,sr=sCam[0],su=sCam[1],sv=sCam[2],px,py,o;
    for(py=0;py<d;py++){var nyd=(py+0.5-R)/R,ty=((py/d)*th)|0;if(ty>=th)ty=th-1;
      for(px=0;px<d;px++){var nx=(px+0.5-R)/R,r2=nx*nx+nyd*nyd;o=(py*d+px)*4;
        if(r2>1){data[o+3]=0;continue;}
        var tx=((px/d)*tw)|0;if(tx>=tw)tx=tw-1;var to=(ty*tw+tx)*4;
        var br;
        if(flat){br=1-0.32*r2;}
        else{var nz=Math.sqrt(1-r2),lam=nx*sr+(-nyd)*su+nz*sv,tf=litFrac(lam);br=ambient+(1-ambient)*tf;}
        data[o]=td[to]*br;data[o+1]=td[to+1]*br;data[o+2]=td[to+2]*br;data[o+3]=255;
      }}
    bx.putImageData(img,0,0);
    c.save();c.beginPath();c.arc(x,y,R,0,7);c.clip();c.drawImage(buf.cv,x-R,y-R);c.restore();}
  // Earth: blue Rayleigh halo (real atmosphere, leans to the sunlit limb). Moon: airless, so its glow is a faint
  // neutral bloom (camera glare), deliberately tighter+weaker than Earth's. Scales with S.glow; S.glow=0 disables.
  var hbuf={};
  function HBUF(d){var b=hbuf[d];if(!b){var cv=document.createElement('canvas');cv.width=d;cv.height=d;b={cv:cv,ctx:cv.getContext('2d')};hbuf[d]=b;}return b;}
  function bodyHalo(c,x,y,R,sCam,flat,isEarth){var gm=(S.glow==null?1:S.glow);if(gm<=0||R<=0)return;
    var s=sCam||[-0.6,0.5,0.6];
    var out=isEarth?1.26:1.14,col=isEarth?'95,165,255':'214,226,240';
    // Composited offscreen: the night-side fade below needs destination-out, which on the main canvas
    // would erase the starfield showing through the ring. Build it in a buffer, then add it with 'lighter'.
    var D=Math.max(8,Math.ceil(2*R*out)),b=HBUF(D),bc=b.ctx,cx=D/2,cy=D/2,bR=D/(2*out);
    bc.setTransform(1,0,0,1,0,0);bc.clearRect(0,0,D,D);bc.globalCompositeOperation='source-over';
    var ox=flat?cx:cx+s[0]*bR*0.10,oy=flat?cy:cy-s[1]*bR*0.10;
    var g=bc.createRadialGradient(ox,oy,bR*0.97,cx,cy,bR*out);
    g.addColorStop(0,'rgba('+col+','+(isEarth?0.55:0.20)*gm+')');
    g.addColorStop(0.38,'rgba('+col+','+(isEarth?0.22:0.07)*gm+')');
    g.addColorStop(1,'rgba('+col+',0)');
    // Ring only (disc punched out): additive blue over bright cloud just washes to white, so keep the
    // halo outside the limb where it reads against space — which is where atmosphere is actually visible.
    bc.save();bc.beginPath();bc.arc(cx,cy,bR*out,0,6.2831853);bc.moveTo(cx+bR*0.995,cy);bc.arc(cx,cy,bR*0.995,0,6.2831853,true);bc.clip();   // moveTo is required: without it canvas joins the two arcs with a straight line and notches the ring
    bc.fillStyle=g;bc.fillRect(0,0,D,D);bc.restore();
    if(!flat){   // Sun on: air only scatters where it's lit, so fade the halo out across the terminator (screen-space sun dir = [sr,-su])
      var lx=s[0],ly=-s[1],m=Math.hypot(lx,ly);
      if(m>1e-4){lx/=m;ly/=m;
        var lg=bc.createLinearGradient(cx+lx*bR*out,cy+ly*bR*out,cx-lx*bR*out,cy-ly*bR*out);
        lg.addColorStop(0,'rgba(0,0,0,0)');lg.addColorStop(0.5,'rgba(0,0,0,0.55)');lg.addColorStop(1,'rgba(0,0,0,1)');
        bc.globalCompositeOperation='destination-out';bc.fillStyle=lg;bc.fillRect(0,0,D,D);bc.globalCompositeOperation='source-over';}}
    c.save();c.globalCompositeOperation='lighter';c.drawImage(b.cv,x-cx,y-cy);c.restore();}
  var SUNW=(function(){var v=[0.68,-0.42,0.60],m=Math.hypot(v[0],v[1],v[2]);return[v[0]/m,v[1]/m,v[2]/m];})();
  function sunCam(phi){var tl=S.tilt*DEG,ct=Math.cos(tl),st=Math.sin(tl),cph=Math.cos(phi),sph=Math.sin(phi);
    var rx=SUNW[0]*cph-SUNW[1]*sph,y1=SUNW[0]*sph+SUNW[1]*cph;
    return [rx, y1*ct-SUNW[2]*st, y1*st+SUNW[2]*ct];}
  function bodyOrDot(c,x,y,which,dotR,hex,blur,k,lit,sCam){var im=bodyImg[which];
    if(im&&im.complete&&im.naturalWidth){
      if(which==='earth'||which==='moon'){var IT=imgTex(which,im),BR=dotR*bscale(),isE=(which==='earth'),amb=isE?0.05:0.015;
        // Pick the treatment from the image itself rather than the body: a 2:1 equirectangular map gets
        // sphere-mapped into a rotating globe; a ~square full-disc photo is already an orthographic view,
        // so it's lit by the true normal instead. Either asset works for either body.
        if(im.naturalWidth>=im.naturalHeight*1.7)
          shadedGlobe(c,x,y,BR,IT.day,IT.lights,-renderPhi/6.2831853+NOW*(isE?0.0000038:0.0000016),sCam||[-0.6,0.5,0.6],amb,!P.sun);
        else
          shadedDisc(c,x,y,BR,IT.day,sCam||[-0.6,0.5,0.6],amb,!P.sun);
        bodyHalo(c,x,y,BR,sCam,!P.sun,isE);return;}
      var d=2*dotR*bscale();c.save();c.beginPath();c.arc(x,y,d/2,0,7);c.clip();c.drawImage(im,x-d/2,y-d/2,d,d);var lg=c.createRadialGradient(x,y,d*0.36,x,y,d/2);lg.addColorStop(0,'rgba(0,0,0,0)');lg.addColorStop(0.7,'rgba(0,0,0,0)');lg.addColorStop(1,'rgba(0,0,0,0.55)');c.fillStyle=lg;c.fillRect(x-d/2,y-d/2,d,d);c.restore();return;}   // non-globe image (e.g. sat icon): flat clipped disc + limb
    if(which==='earth'||which==='moon'){var T=which==='earth'?earthTex():moonTex();
      drawGlobe(c,x,y,dotR,T.day,T.lights,NOW*(which==='earth'?0.0000038:0.0000016),which==='earth',hex,blur,sCam||[-0.6,0.5,0.6],!P.sun);
      bodyHalo(c,x,y,dotR,sCam,!P.sun,which==='earth');return;}
    if(lit){
      if(blur>0){c.save();c.shadowColor=hex;c.shadowBlur=blur;c.fillStyle=hex;c.beginPath();c.arc(x,y,dotR*0.85,0,7);c.fill();c.restore();}
      var g=c.createRadialGradient(x-dotR*0.42,y-dotR*0.5,dotR*0.12,x,y,dotR*1.04);
      g.addColorStop(0,lit);g.addColorStop(0.55,hex);g.addColorStop(1,'#06080e');
      c.fillStyle=g;c.beginPath();c.arc(x,y,dotR,0,7);c.fill();return;}
    dot(c,x,y,dotR,hex,blur);}
  function drawLag(c,p,label,k){var r=3.6*k;c.strokeStyle='rgba(255,150,90,0.8)';c.lineWidth=Math.max(1,1*k);
    c.beginPath();c.moveTo(p[0]-r,p[1]);c.lineTo(p[0]+r,p[1]);c.moveTo(p[0],p[1]-r);c.lineTo(p[0],p[1]+r);c.stroke();
    c.fillStyle='rgba(255,170,110,0.9)';c.font=Math.round(9.5*k)+'px ui-monospace, Menlo, monospace';c.textAlign='left';c.textBaseline='middle';
    c.fillText(label,p[0]+r+3,p[1]);}
  function drawLaunch(c,pr,bp,ring,inc,dPhase,dRate,seed,k,lf){
    var PER=20000, MIS=9000;                                               // 9 s mission, then ~11 s idle (≈ one depot orbit) before the next tanker
    var tm=((NOW+seed*PER)%PER+PER)%PER; if(tm>MIS)return; var cyc=tm/MIS;  // cyc 0..1 across the active mission; seed staggers the two tankers
    var dAng=dPhase+dRate*NOW, rS=ring*0.11;
    var ud=keplerPos(1,0,inc,0,0,dAng), th=keplerPos(1,0,inc,0,0,dAng+Math.PI/2);
    var O=[bp[0]+ring*ud[0],bp[1]+ring*ud[1],bp[2]+ring*ud[2]];             // depot (RDV point)
    function cbz(A,B,C,D,u){var m=1-u,a=m*m*m,b=3*m*m*u,d=3*m*u*u,e=u*u*u;
      return [a*A[0]+b*B[0]+d*C[0]+e*D[0],a*A[1]+b*B[1]+d*C[1]+e*D[1],a*A[2]+b*B[2]+d*C[2]+e*D[2]];}
    var pos;
    if(cyc<0.33){                                                          // ASCENT: pad → depot (gravity-turn)
      var ul=keplerPos(1,0,inc,0,0,dAng-0.9);
      var L =[bp[0]+rS*ul[0],bp[1]+rS*ul[1],bp[2]+rS*ul[2]];
      var A1=[bp[0]+ring*0.5*ul[0],bp[1]+ring*0.5*ul[1],bp[2]+ring*0.5*ul[2]];
      var A2=[O[0]-ring*0.5*th[0],O[1]-ring*0.5*th[1],O[2]-ring*0.5*th[2]];
      pos=cbz(L,A1,A2,O,cyc/0.33);
    } else if(cyc<0.63){ pos=O; }                                          // RDV: docked at the depot
    else {                                                                 // DESCENT: depot → surface (return, lands downrange)
      var dl=keplerPos(1,0,inc,0,0,dAng+0.9);
      var Ld=[bp[0]+rS*dl[0],bp[1]+rS*dl[1],bp[2]+rS*dl[2]];
      var D1=[O[0]+ring*0.5*th[0],O[1]+ring*0.5*th[1],O[2]+ring*0.5*th[2]];
      var D2=[bp[0]+ring*0.5*dl[0],bp[1]+ring*0.5*dl[1],bp[2]+ring*0.5*dl[2]];
      pos=cbz(O,D1,D2,Ld,(cyc-0.63)/0.37);
    }
    var p=pr(pos);dot(c,p[0],p[1],MARK.rocket*k,'#ffffff',MARK.rocket*1.4*k*S.glow);   // rocket = plain white; size = MARK.rocket
    if(lf&&labeled('tanker'))drawLabel(c,p[0],p[1],'Tanker',-(MARK.rocket*k+10),lf);}        // tanker label to the LEFT of the rocket
  function fillBg(c,W,H){c.fillStyle=S.bg;c.fillRect(0,0,W,H);}
  function bgDepth(c,W,H){var g=c.createRadialGradient(W/2,H*0.46,0,W/2,H*0.46,Math.max(W,H)*0.62);
    g.addColorStop(0,'rgba(30,42,70,0.22)');g.addColorStop(0.5,'rgba(14,20,36,0.12)');g.addColorStop(1,'rgba(0,0,0,0)');
    c.fillStyle=g;c.fillRect(0,0,W,H);}
  // The depth gradient spans only ~15 brightness levels across hundreds of px, so on 8-bit panels it
  // quantises into visible concentric rings (obvious on cheap/TN screens, invisible on a good one).
  // Dither it: add sub-level noise so pixels round to either side of a step and the band edges dissolve.
  var noiseCv=null;
  function noiseTile(){if(!noiseCv){var n=64,cv=document.createElement('canvas');cv.width=n;cv.height=n;
      var g2=cv.getContext('2d'),im=g2.createImageData(n,n),d=im.data,i,v,seed=987654321;
      for(i=0;i<n*n;i++){seed=(seed*1103515245+12345)&0x7fffffff;v=(seed/0x7fffffff*255)|0;
        d[i*4]=v;d[i*4+1]=v;d[i*4+2]=v;d[i*4+3]=255;}
      g2.putImageData(im,0,0);noiseCv=cv;}return noiseCv;}
  function bgDither(c,W,H){   // pattern is built per call (cheap) so this is safe on export/snapshot contexts too
    c.save();c.globalCompositeOperation='lighter';c.globalAlpha=0.014;   // ~±2 levels: kills the rings, mean lift is imperceptible
    c.fillStyle=c.createPattern(noiseTile(),'repeat');c.fillRect(0,0,W,H);c.restore();}
  var MWBN=(function(){var v=[0.32,0.44,0.84],m=Math.hypot(v[0],v[1],v[2]);return[v[0]/m,v[1]/m,v[2]/m];})();
  var STARS=(function(){var a=[],seed=20240718,rnd=function(){seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff;},i,u,th,r,bn=MWBN;
    for(i=0;i<1200;i++){u=rnd()*2-1;th=rnd()*TWO;r=Math.sqrt(1-u*u);
      a.push([r*Math.cos(th),r*Math.sin(th),u,rnd()*0.9+0.4,rnd()*0.5+0.18]);}
    for(i=0;i<5200;i++){u=rnd()*2-1;th=rnd()*TWO;r=Math.sqrt(1-u*u);var dx=r*Math.cos(th),dy=r*Math.sin(th),dz=u;
      var dd=Math.abs(dx*bn[0]+dy*bn[1]+dz*bn[2]);if(dd>0.19)continue;
      a.push([dx,dy,dz,rnd()*0.55+0.28,(rnd()*0.24+0.09)*(1-dd/0.19)]);}
    for(i=0;i<18;i++){u=rnd()*2-1;th=rnd()*TWO;r=Math.sqrt(1-u*u);
      a.push([r*Math.cos(th),r*Math.sin(th),u,rnd()*1.1+1.3,rnd()*0.25+0.55]);}
    return a;})();
  var MWNEB=(function(){var a=[],seed=99177,rnd=function(){seed=(seed*1103515245+12345)&0x7fffffff;return seed/0x7fffffff;},i,u,th,r,bn=MWBN;
    for(i=0;i<130;i++){u=rnd()*2-1;th=rnd()*TWO;r=Math.sqrt(1-u*u);var dx=r*Math.cos(th),dy=r*Math.sin(th),dz=u;
      var dd=Math.abs(dx*bn[0]+dy*bn[1]+dz*bn[2]);if(dd>0.11)continue;
      a.push([dx,dy,dz,rnd()*0.09+0.05,(rnd()*0.05+0.03)*(1-dd/0.11)]);}
    return a;})();
  function drawStars(c,W,H,phi){
    var tl=S.tilt*DEG,ct=Math.cos(tl),st=Math.sin(tl),cph=Math.cos(phi),sph=Math.sin(phi);
    var cx=W/2,cy=H/2,R=0.56*Math.hypot(W,H),rr=Math.max(0.4,Math.min(W,H)/1100),mwr=Math.min(W,H),i,s,x,y,z,yv,zv;
    c.save();c.globalCompositeOperation='lighter';
    for(i=0;i<MWNEB.length;i++){s=MWNEB[i];
      x=s[0]*cph-s[1]*sph; y=s[0]*sph+s[1]*cph; z=s[2];
      yv=y*ct-z*st; zv=y*st+z*ct; if(zv<-0.15)continue;
      var nx=cx+x*R,ny=cy-yv*R,nrad=s[3]*mwr,na=s[4]*Math.min(1,0.4+zv);
      var ng=c.createRadialGradient(nx,ny,0,nx,ny,nrad);
      ng.addColorStop(0,'rgba(170,182,220,'+na.toFixed(3)+')');ng.addColorStop(1,'rgba(170,182,220,0)');
      c.fillStyle=ng;c.beginPath();c.arc(nx,ny,nrad,0,7);c.fill();}
    c.restore();
    c.fillStyle='#c9d3e6';
    for(i=0;i<STARS.length;i++){s=STARS[i];
      x=s[0]*cph-s[1]*sph; y=s[0]*sph+s[1]*cph; z=s[2];
      yv=y*ct-z*st; zv=y*st+z*ct;
      if(zv<0)continue;
      c.globalAlpha=s[4]*Math.min(1,0.3+zv);
      c.beginPath();c.arc(cx+x*R,cy-yv*R,s[3]*rr,0,7);c.fill();}
    c.globalAlpha=1;}
  var AMBS=[{body:0,phase:1.1,rate:0.00060},{body:1,phase:2.4,rate:0.00095}];
  function arcIndex(L,cum,hi){var lo=0,h=hi,m;while(lo<h){m=(lo+h)>>1;if(cum[m]<L)lo=m+1;else h=m;}return lo;}
  // Toggleable orbit-phase colours (P.phaseColors). Brand palette — one colour per mission regime:
  // LEO (Earth parking/raise/staging/return) · TLI+TEI (the transfer arcs) · LLO (lunar coil).
  var PHASE_RGB={LEO:'213,255,90', GTO:'251,149,97', GEO:'171,181,180', TLI:'255,85,0', LLO:'92,136,162'};   // brand: solar · mars-soft · faring-300 · mars · steel blue
  function trailPaint(c,pts,head,total,rgb,k,full,occ,env,grow,cols,wrapped){env=env==null?1:env;c.lineWidth=0.85*k*S.lw;c.lineJoin='round';c.lineCap='round';var i,al,cur,prev;
    var sc=cols?function(idx){return cols[idx]||rgb;}:function(){return rgb;};   // per-sample phase colour, else the single trail colour
    if(full){for(i=1;i<=total;i++){if(occ&&(occ(pts[i])||occ(pts[i-1])))continue;c.strokeStyle='rgba('+sc(i)+',0.5)';c.beginPath();c.moveTo(pts[i-1][0],pts[i-1][1]);c.lineTo(pts[i][0],pts[i][1]);c.stroke();}return;}
    if(grow){var lead=Math.max(1,total*0.16);
      for(i=1;i<=(wrapped?total:head);i++){if(occ&&(occ(pts[i])||occ(pts[i-1])))continue;   // wrapped (past one loop): every sample drawn, age measured around the loop
        al=(0.30+0.55*Math.max(0,1-((head-i+total)%total)/lead))*env;c.strokeStyle='rgba('+sc(i)+','+al.toFixed(3)+')';
        c.beginPath();c.moveTo(pts[i-1][0],pts[i-1][1]);c.lineTo(pts[i][0],pts[i][1]);c.stroke();}return;}
    var TAIL=Math.min(total,Math.max(40,Math.round(total*0.62*(P.trailLen==null?1:P.trailLen)))),j;
    for(j=0;j<TAIL;j++){cur=((head-j)%total+total)%total;prev=((head-j-1)%total+total)%total;
      if(Math.abs(cur-prev)!==1)continue;
      if(occ&&(occ(pts[cur])||occ(pts[prev])))continue;
      al=(1-j/TAIL);al=al*al*0.92*env;if(al<0.012)continue;
      c.strokeStyle='rgba('+sc(cur)+','+al.toFixed(3)+')';c.beginPath();c.moveTo(pts[prev][0],pts[prev][1]);c.lineTo(pts[cur][0],pts[cur][1]);c.stroke();}
    c.save();c.globalCompositeOperation='lighter';var HOT=Math.min(TAIL,14),hw;
    for(j=0;j<HOT;j++){cur=((head-j)%total+total)%total;prev=((head-j-1)%total+total)%total;
      if(Math.abs(cur-prev)!==1)continue;if(occ&&(occ(pts[cur])||occ(pts[prev])))continue;
      hw=(1-j/HOT);hw=hw*hw*0.5*env;if(hw<0.01)continue;
      c.strokeStyle='rgba(235,242,255,'+hw.toFixed(3)+')';c.lineWidth=0.85*k*S.lw*(1+0.5*(1-j/HOT));
      c.beginPath();c.moveTo(pts[prev][0],pts[prev][1]);c.lineTo(pts[cur][0],pts[cur][1]);c.stroke();}
    c.restore();}

  // ================= PAINT =================
  function labeled(key){ return labels && (!labelSet || labelSet.indexOf(key)>=0); }
  // Per-frame label placement registry: bodies and orbit tags often crowd the same few pixels (Earth+LEO+Tanker,
  // Moon+LLO+OTV+Depot). Claim a box per label and slide it vertically to the nearest free slot so none overlap.
  var labelBoxes=[];
  function labelSlot(x,y,w,h){
    var step=h+3,tries=[0,-1,1,-2,2,-3,3,-4,4,-5,5],t,i,ny,hit;
    for(t=0;t<tries.length;t++){ ny=y+tries[t]*step; hit=false;
      for(i=0;i<labelBoxes.length;i++){var b=labelBoxes[i];
        if(x<b.x+b.w && x+w>b.x && ny-h/2<b.y+b.h/2 && ny+h/2>b.y-b.h/2){hit=true;break;} }
      if(!hit){ labelBoxes.push({x:x,y:ny,w:w,h:h}); return ny; } }
    return y; }
  function drawLabel(c,x,y,text,off,lf){                                 // small mono label offset off the body; off<0 → placed to the left
    c.save();c.font=lf+'px ui-monospace, SFMono-Regular, Menlo, monospace';c.textAlign=off<0?'right':'left';c.textBaseline='middle';
    var tw=c.measureText(text).width, tx=x+off, ty=labelSlot(off<0?tx-tw:tx, y, tw, lf);
    c.shadowColor='rgba(0,0,0,0.7)';c.shadowBlur=3;                     // subtle backing so text stays legible over lines/stars
    c.fillStyle='rgba(220,228,242,0.92)';c.fillText(text, tx, ty);c.restore(); }
  // Phase tag on an arc: pushed radially OUT from its home body (dx,dy = anchor − body) so it clears the line, tinted the phase colour.
  function drawOrbitLabel(c,x,y,text,dx,dy,lf,rgb){var L=Math.hypot(dx,dy)||1,ux=dx/L,uy=dy/L,px=14;
    c.save();c.font=lf+'px ui-monospace, SFMono-Regular, Menlo, monospace';c.textAlign=ux<0?'right':'left';c.textBaseline='middle';
    var tw=c.measureText(text).width, tx=x+ux*px, ty=labelSlot(ux<0?tx-tw:tx, y+uy*px, tw, lf);
    c.shadowColor='rgba(0,0,0,0.82)';c.shadowBlur=4;c.fillStyle='rgba('+rgb+',0.96)';c.fillText(text, tx, ty);c.restore(); }
  function paint(c,W,H,head,phi,o){
    o=o||{};renderPhi=phi;labelBoxes.length=0;var k=skf(W,H)*zoom,kl=skf(W,H),mk=kl*markScale,lf=Math.max(9,Math.min(15,Math.round(11*kl*Math.sqrt(markScale)*labelScale))),total=lastHead();if(!o.transparent){fillBg(c,W,H);bgDepth(c,W,H);bgDither(c,W,H);drawStars(c,W,H,phi);}else c.clearRect(0,0,W,H);   // transparent still has to clear, or a live loop stacks trails forever   // k = bodies (·zoom); kl = strokes (constant); mk = dot markers (constant · markScale); lf = label font px
    var pr=projector(W,H,phi),sCam=sunCam(phi),i,e;
    if(P.showMoon){c.strokeStyle='rgba('+hexRGB(S.ref)+','+S.refop+')';c.lineWidth=1*kl*S.lw;c.beginPath();
      for(i=0;i<=total;i++){e=pr(traj.moon[i]);if(i===0)c.moveTo(e[0],e[1]);else c.lineTo(e[0],e[1]);}c.stroke();}
    var eP=pr([0,0,0]), mP=pr(traj.moon[head]);
    var SCbody=Math.min(W,H)*0.5/((traj.rMax||aMoon)*1.14)*zoom;                     // projector's linear scale (px per sim-unit)
    var eR=(P.mode==='mission'||P.mode==='dest')?Math.max(3,R_E*SCbody):6.5*k, mR=traj.hideMoon?0:4*k;                // mission: draw Earth at its TRUE radius so LEO/staging sit above the surface (not swallowed by the icon); orbit-mode keeps the visible icon
    function occ(p){var dx=p[0]-eP[0],dy=p[1]-eP[1];
      if(dx*dx+dy*dy<eR*eR*0.82 && p[2]<eP[2])return true;
      dx=p[0]-mP[0];dy=p[1]-mP[1];return (dx*dx+dy*dy<mR*mR*0.82 && p[2]<mP[2]);}
    bodyOrDot(c,eP[0],eP[1],'earth',eR,S.earth,16*k*S.glow,k,'#b7ccff',sCam);
    if(labeled('earth'))drawLabel(c,eP[0],eP[1],'Earth',eR+10,lf);
    var spts=[];for(i=0;i<=total;i++)spts.push(pr(satPlot(i)));
    var trailCols=(P.phaseColors&&(P.mode==='mission'||P.mode==='dest')&&traj.tel)?traj.tel.map(function(t){return (t&&PHASE_RGB[t.ph])||hexRGB(S.sat);}):null;   // per-phase brand colours when P.phaseColors on (mission only)
    if(P.showTrail)trailPaint(c,spts,head,total,hexRGB(S.sat),kl,o.full,occ,o.env,o.grow,trailCols,o.wrapped);   // kl → constant trail thickness
    if(!traj.hideMoon){ c.save(); c.globalAlpha=(o.env==null?1:o.env);   // fades with the trail: the Moon belongs to the lunar run, Earth belongs to the frame
      bodyOrDot(c,mP[0],mP[1],'moon',mR,S.moon,8*k*S.glow,k,'#eef2f8',sCam);
      if(labeled('moon'))drawLabel(c,mP[0],mP[1],'Moon',mR+10,lf); c.restore(); }
    if(P.showSats){var j,A,bp,rad,inc,ang,uu,asp;for(j=0;j<AMBS.length;j++){A=AMBS[j];
      if(A.body===0){bp=[0,0,0];rad=STAGE_R;inc=P.inc*DEG;}
      else{bp=traj.moon[head];rad=P.mag*(R_M+(P.mode==='mission'?P.lloAlt:P.alt));inc=(P.mode==='mission'?P.lloInc:P.inc)*DEG;}
      ang=A.phase+A.rate*NOW;uu=keplerPos(rad,0,inc,0,0,ang);
      asp=pr([bp[0]+uu[0],bp[1]+uu[1],bp[2]+uu[2]]);if(occ(asp))continue;twinkleDot(c,asp[0],asp[1],MARK.depot*mk,'#e6bf5c','#e6bf5c',MARK.depot*0.7*mk*S.glow);
      if(labeled('depot'))drawLabel(c,asp[0],asp[1],'Depot',MARK.depot*mk+10,lf);}}   // depot = flat gold (no bright core); size = MARK.depot · markScale
    if(P.showFleet && P.mode==='mission'){var fd,foff,fa,ca,sa,fidx,fq,fp,rt=traj.rate||0,
        mfrac=(traj.missionOrbits&&traj.loopOrbits)?traj.missionOrbits/traj.loopOrbits:1,mSamp=Math.round(total*mfrac),NF=Math.max(1,Math.min(24,Math.round(P.fleetCount==null?12:P.fleetCount))),
        cum=traj.cum,Lm=(P.fleetDist&&cum)?cum[Math.min(cum.length-1,mSamp)]:0,
        srgb=hexRGB(S.sat),tlm=o.fleetTrail!=null?o.fleetTrail:(P.trailLen==null?1:P.trailLen),TL=Math.min(total,tlm<=0?0:o.fleetTrail!=null?Math.round(total*0.4*tlm):Math.max(40,Math.round(total*0.4*tlm))),fa2=o.fleetAlpha==null?1:o.fleetAlpha,jj,ci2,pi2,qb,pb2,pa2,al2;
      for(fd=1;fd<=NF;fd++){
        if(P.fleetDist&&cum&&Lm>0){foff=arcIndex(fd/(NF+1)*Lm,cum,mSamp);}
        else{foff=Math.round(fd/(NF+1)*mSamp);}
        fa=rt*foff;ca=Math.cos(fa);sa=Math.sin(fa);
        if(o.launch&&!o.wrapped&&head<foff)continue;                                       // launch-gated (push-back video): escort fd lifts off once the lead is foff samples in
        fidx=((head-foff)%total+total)%total;
        if(fa2<=0)continue;if(P.fleetTrail&&TL>0){c.lineWidth=1*kl*S.lw;pa2=null;pi2=-9;
          for(jj=0;jj<TL;jj+=2){if(o.launch&&!o.wrapped&&jj>fidx)break;ci2=((fidx-jj)%total+total)%total;   // …and its trail never reaches back past its own launch
            pb2=pr(escortPos(ci2,foff,ca,sa,total));
            if(pa2&&Math.abs(ci2-pi2)<=3){al2=(1-jj/TL);al2=al2*al2*0.5*fa2;   // escortPos is now seamless across LOI/TEI — no regime pen-up needed, only the loop-wrap guard
              c.strokeStyle='rgba('+(trailCols?(trailCols[ci2]||srgb):srgb)+','+al2.toFixed(3)+')';c.beginPath();c.moveTo(pa2[0],pa2[1]);c.lineTo(pb2[0],pb2[1]);c.stroke();}   // escort trails share the OTV's per-phase colours when P.phaseColors is on
            pa2=pb2;pi2=ci2;}}
        fp=pr(escortPos(fidx,foff,ca,sa,total));
        if(occ(fp))continue;c.save();c.globalAlpha=fa2;bodyOrDot(c,fp[0],fp[1],'sat',MARK.drone*mk,S.sat,MARK.drone*2*mk*S.glow,mk);c.restore();}}   // escorts = same size as the main drone (MARK.drone · markScale)
    if(P.showHop){
      drawLaunch(c,pr,traj.moon[head], P.mag*(R_M+(P.mode==='mission'?P.lloAlt:P.alt)), (P.mode==='mission'?P.lloInc:P.inc)*DEG, AMBS[1].phase, AMBS[1].rate, 0.20, mk, lf);
      drawLaunch(c,pr,[0,0,0], STAGE_R, P.inc*DEG, AMBS[0].phase, AMBS[0].rate, 0.66, mk, lf);}   // mk → rockets sized by MARK.rocket · markScale
    if(P.showLag){var mw=traj.moon[head],md=Math.hypot(mw[0],mw[1],mw[2])||1,ux=mw[0]/md,uy=mw[1]/md,uz=mw[2]/md;
      drawLag(c,pr([mw[0]-lagR*ux,mw[1]-lagR*uy,mw[2]-lagR*uz]),'L1',k);
      drawLag(c,pr([mw[0]+lagR*ux,mw[1]+lagR*uy,mw[2]+lagR*uz]),'L2',k);}
    // burn flashes — warm expanding shock at each impulsive-Δv point (TLI / LOI / TEI / staging kicks) as the OTV passes it
    if(P.showBurns && traj.burns && P.mode==='mission'){var bi,B,dd,inten,bp2,BR,bg2,BURNW=Math.max(24,Math.round(total*0.012));
      c.save();c.globalCompositeOperation='lighter';
      for(bi=0;bi<traj.burns.length;bi++){B=traj.burns[bi];dd=head-B.i;
        if(dd>=0&&dd<BURNW){inten=1-dd/BURNW;bp2=spts[B.i];if(occ(bp2))continue;
          BR=(4+(1-inten)*20)*kl;
          bg2=c.createRadialGradient(bp2[0],bp2[1],0,bp2[0],bp2[1],BR);
          bg2.addColorStop(0,'rgba(255,224,160,'+(0.7*inten).toFixed(3)+')');
          bg2.addColorStop(0.45,'rgba(255,150,60,'+(0.32*inten).toFixed(3)+')');
          bg2.addColorStop(1,'rgba(255,120,40,0)');
          c.fillStyle=bg2;c.beginPath();c.arc(bp2[0],bp2[1],BR,0,7);c.fill();
          c.strokeStyle='rgba(255,205,130,'+(0.55*inten).toFixed(3)+')';c.lineWidth=Math.max(1,1.3*kl);
          c.beginPath();c.arc(bp2[0],bp2[1],BR*0.82,0,7);c.stroke();}}
      c.restore();}
    var sh=spts[head];c.save();c.globalAlpha=(o.env==null?1:o.env);
    var db=MARK.drone*2.3*mk;   // drone-head bloom radius (MARK.drone · markScale)
    c.globalCompositeOperation='lighter';var hg=c.createRadialGradient(sh[0],sh[1],0,sh[0],sh[1],db);
    hg.addColorStop(0,'rgba('+hexRGB(S.sat)+',0.55)');hg.addColorStop(0.5,'rgba('+hexRGB(S.sat)+',0.14)');hg.addColorStop(1,'rgba('+hexRGB(S.sat)+',0)');
    c.fillStyle=hg;c.beginPath();c.arc(sh[0],sh[1],db,0,7);c.fill();c.globalCompositeOperation='source-over';
    bodyOrDot(c,sh[0],sh[1],'sat',MARK.drone*mk,S.sat,MARK.drone*2*mk*S.glow,mk);c.restore();   // drone ship size = MARK.drone · markScale
    if(labeled('otv'))drawLabel(c,sh[0],sh[1],'OTV',MARK.drone*mk+10,lf);   // OTV = the orbital transfer vehicle
    if(orbitLabels && (P.mode==='mission'||P.mode==='dest') && traj.orbitTags){                 // phase tags on the arcs, each pushed out from its home body
      var OT=traj.orbitTags,oi,g,ap,home,col;
      for(oi=0;oi<OT.length;oi++){g=OT[oi];
        if(g.ph==='MOON'){ if(!P.showMoon)continue; ap=pr(traj.moon[g.i]); home=eP; col=hexRGB(S.ref); }
        else{ ap=pr(satPlot(g.i)); home=(g.ph==='LLO')?mP:eP; col=PHASE_RGB[g.ph]||hexRGB(S.sat); }
        if(occ(ap))continue;
        drawOrbitLabel(c,ap[0],ap[1],g.text,ap[0]-home[0],ap[1]-home[1],lf,col);}}
  }

  // ================= SIZING / LOOP =================
  function drawMs(){return Math.max(2000,P.animDur*1000);}
  // head may run past one loop (cycle mode): wrap it and tell paint the trail is whole, the same
  // way renderFrameFn does for long video exports. Everything downstream indexes the sample arrays
  // by head, so an unwrapped head reads off the end of traj.moon and throws.
  function drawFrame(head,phi,full,env,grow,wrap){ var total=lastHead(), wrapped=(wrap!=null?!!wrap:head>total);
    if(head>total) head=head%total;                                     // head may run past one loop in cycle mode; paint indexes the sample arrays by it
    telHead=head; paint(ctx,W,H,head,phi,{transparent:transparent,full:full,env:env,grow:grow,wrapped:wrapped}); }
  function staticFull(){ drawFrame(lastHead(), camYaw, true); }
  // Paint one frame into an arbitrary 2D context at an arbitrary head/phi (drives studio PNG + video export).
  // opts.zoom / panX / panY override the camera for this frame only (animated push-back); opts.launch gates the escorts.
  function renderFrameFn(targetCtx, w, h, opts){ opts=opts||{};
    if(opts.now!=null) NOW=opts.now;                                   // advance rocket/star/globe timing for video
    var head=opts.head!=null?opts.head:lastHead(), phi=opts.phi!=null?opts.phi:camYaw;
    var total=lastHead(), wrapped=head>total; if(wrapped) head=head%total;  // head may run past one loop (long videos): the mission loops seamlessly
    var z0=zoom,px0=panX,py0=panY;
    if(opts.zoom!=null)zoom=opts.zoom; if(opts.panX!=null)panX=opts.panX; if(opts.panY!=null)panY=opts.panY;
    try{ paint(targetCtx, w, h, head, phi, {transparent:!!opts.transparent, full:!!opts.full, env:opts.env, grow:!!opts.grow, launch:!!opts.launch, wrapped:wrapped, fleetTrail:opts.fleetTrail, fleetAlpha:opts.fleetAlpha}); }
    finally{ zoom=z0; panX=px0; panY=py0; } }

  var playing = !reduce, t0=null, rafId=null, doneFired=false;
  function frame(now){ if(t0===null)t0=now; NOW=now; camPhi=camYaw+S.drift*Math.sin(now*CAM_W);   // growTrail: the head starts at 0, so the path draws itself; in cycle mode it then runs past one loop and the trail stays whole
    var total=lastHead(), raw=(now-t0)/drawMs(); if(raw<0)raw=0;
    var ended=playOnce&&raw>=1, f, wrap=false, head;
    if(playOnce)        f=raw>1?1:raw;
    else if(cycleTrail){ f=raw%1; wrap=raw>=1; }                                     // past one loop: the trail stays whole instead of rebuilding from empty
    else                f=((raw%1)+1)%1;
    head=traj.prog?progAt(f):Math.round(f*total);                                    // a progress table paces by screen time; without one, by sample count
    if(head<1)head=1; if(head>total)head=total;
    drawFrame(head,camPhi,false,envLive,growTrail,wrap);
    if(ended||now-lastTel>=TEL_MS){ lastTel=now; fireTelemetry(head); }   // throttled telemetry (~8 Hz); the final frame always emits
    if(raw>=1&&onDone&&!doneFired){ doneFired=true; onDone(); }        // first pass complete — fires whether it then stops or keeps cycling
    // Stop WITHOUT pause(): pause() repaints via staticFull(), which draws the trail in 'full'
    // style and would visibly restyle the picture at the moment it comes to rest.
    if(ended){ playing=false; rafId=null; return; }
    if(playing) rafId=raf(frame); }
  function play(){ if(playing && rafId!=null) return; playing=true; doneFired=false; t0=null; rafId=raf(frame); }   // replays a playOnce run from its first sample
  function pause(){ playing=false; caf(rafId); rafId=null; staticFull(); }

  function resize(w,h,ratio){
    w=Math.max(1,Math.round(w||0)); h=Math.max(1,Math.round(h||0));
    dpr = ratio || dprGet();
    W=w; H=h;
    canvas.style.width=w+'px'; canvas.style.height=h+'px';
    canvas.width=Math.round(w*dpr); canvas.height=Math.round(h*dpr);
    ctx.setTransform(dpr,0,0,dpr,0,0);
    if(!playing) staticFull();
  }

  // ================= INTERACTION (optional) =================
  var teardown=[];
  function on(el,ev,fn,opts){ el.addEventListener(ev,fn,opts); teardown.push(function(){el.removeEventListener(ev,fn,opts);}); }
  function fireCamera(){ if(onCamera) onCamera({tilt:S.tilt, yaw:camYaw, zoom:zoom, panX:panX, panY:panY}); }
  // ---- telemetry: real mission state (vis-viva units) for a host HUD; mission mode only. All calcs live here. ----
  function telemetry(head){
    var t=traj.tel; if((P.mode!=='mission'&&P.mode!=='dest')||!t||!t.length) return null;
    var n=t.length-1, h=Math.max(0,Math.min(n,Math.round(head||0))), r=t[h];
    var mu=r.body==='moon'?muM:muE, R=r.body==='moon'?R_M:R_E;
    var v=Math.sqrt(Math.max(0,mu*(2/r.r-1/r.a)));                    // vis-viva speed, km/s
    // real spacecraft position: earth-phase samples are true; in LLO divide the coil offset back out of the magnified render
    var mw=traj.moon[h], sw=(traj.satTrue||traj.sat)[h], sx,sy,sz;
    if(r.body==='moon'){ var mg=P.mag||1; sx=mw[0]+(sw[0]-mw[0])/mg; sy=mw[1]+(sw[1]-mw[1])/mg; sz=mw[2]+(sw[2]-mw[2])/mg; }
    else { sx=sw[0]; sy=sw[1]; sz=sw[2]; }
    var dMoon=Math.hypot(sx-mw[0],sy-mw[1],sz-mw[2]);                 // centre-to-centre, km
    var dEarth=Math.hypot(sx,sy,sz);
    var fpa=Math.atan2(r.e*Math.sin(r.nu),1+r.e*Math.cos(r.nu))/DEG;  // flight-path angle (deg): 0 = local horizontal (circular / apsis)
    var ta=(((r.nu%TWO)+TWO)%TWO)/DEG;
    return {phase:r.ph, label:r.label, body:r.body, progress:n>0?h/n:0,
      speed:Math.round(v*1000)/1000,                                 // km/s
      altitude:Math.round(r.r-R),                                    // km above the current primary's surface
      distToMoon:Math.round(dMoon), distToMoonSurface:Math.round(dMoon-R_M),      // km (centre / surface)
      distToEarth:Math.round(dEarth), distToEarthSurface:Math.round(dEarth-R_E),  // km (centre / surface)
      apoapsis:Math.round(r.a*(1+r.e)-R), periapsis:Math.round(r.a*(1-r.e)-R),    // km altitude of the current orbit
      eccentricity:Math.round(r.e*1e4)/1e4,
      period:Math.round(periodDays(r.a,mu)*24*1000)/1000,            // orbital period of the current arc, hours
      trueAnomaly:Math.round(ta*10)/10,                              // deg
      flightPathAngle:Math.round(fpa*10)/10,                         // deg
      t:Math.round(r.t*100)/100,                                     // mission-elapsed days (real)
      tRemaining:Math.round((t[n].t-r.t)*100)/100,                   // days to loop/mission end (real)
      version:TEL_VERSION};
  }
  function fireTelemetry(head){ if(!onTelemetry) return; var p=telemetry(head); if(!p) return;
    if(p.label!==lastPhaseLabel){ p.phaseChanged=true; lastPhaseLabel=p.label; }   // first tick after a leg transition
    onTelemetry(p); }
  function attachInteractive(){
    var dragging=false,lastX=0,lastY=0;
    on(canvas,'pointerdown',function(ev){dragging=true;lastX=ev.clientX;lastY=ev.clientY;try{canvas.setPointerCapture(ev.pointerId);}catch(e){}});
    on(canvas,'pointermove',function(ev){if(!dragging)return;
      var dx=ev.clientX-lastX,dy=ev.clientY-lastY;lastX=ev.clientX;lastY=ev.clientY;
      if(ev.shiftKey||(ev.buttons&2)){panX+=dx;panY+=dy;}
      else{camYaw+=dx*0.006; S.tilt=Math.max(0,Math.min(88,S.tilt-dy*0.25));}
      fireCamera();
      if(!playing)drawFrame(lastHead(),camYaw,true);});
    on(canvas,'pointerup',function(){dragging=false;});
    on(canvas,'pointercancel',function(){dragging=false;});
    on(canvas,'contextmenu',function(ev){ev.preventDefault();});
    on(canvas,'wheel',function(ev){
      if(wheelModifierOnly && !ev.ctrlKey && !ev.metaKey)return;
      ev.preventDefault();
      var oz=zoom; zoom=Math.max(0.3,Math.min(40,zoom*Math.exp(-ev.deltaY*0.0012)));
      var w=canvas.clientWidth,h=canvas.clientHeight;
      panX+=(ev.offsetX-(w/2+panX))*(1-zoom/oz); panY+=(ev.offsetY-(h/2+panY))*(1-zoom/oz);
      fireCamera();
      if(!playing)drawFrame(lastHead(),camYaw,true);},{passive:false});
    on(canvas,'dblclick',function(){zoom=1;camYaw=0;panX=0;panY=0;fireCamera();if(!playing)drawFrame(lastHead(),camYaw,true);});
  }

  // ================= INIT =================
  compute();
  var iw = config.width || canvas.clientWidth || canvas.width || 800;
  var ih = config.height || canvas.clientHeight || canvas.height || 600;
  resize(iw, ih, config.dpr);
  if(interactive) attachInteractive();
  if(playing) play(); else staticFull();

  // ================= PUBLIC API =================
  return {
    // Live-update config. Pass {P:{...}} / {S:{...}} to merge, zoom/panX/panY/yaw/bscale to set,
    // recompute:true when a sim param (mode/preset/alt/inc/...) changed.
    setConfig: function(next){ next=next||{};
      if(next.P) assign(P, next.P);
      if(next.S) assign(S, next.S);
      if(next.zoom!=null) zoom=next.zoom;
      if(next.panX!=null) panX=next.panX;
      if(next.panY!=null) panY=next.panY;
      if(next.yaw!=null) camYaw=next.yaw;
      if(next.cx!=null) cxFrac=next.cx;
      if(next.cy!=null) cyFrac=next.cy;
      if(next.bscale!=null) bscaleVal=next.bscale;
      if(next.markScale!=null) markScale=next.markScale;
      if(next.labelScale!=null) labelScale=next.labelScale;
      if(next.labels!=null) labels=!!next.labels;
      if(next.labelSet!==undefined) labelSet=next.labelSet||null;
      if(next.orbitLabels!=null) orbitLabels=!!next.orbitLabels;
      if(next.transparent!=null) transparent=!!next.transparent;
      if(next.growTrail!=null) growTrail=!!next.growTrail;
    if(next.cycle!=null) cycleTrail=!!next.cycle;
    if(next.once!=null) playOnce=!!next.once;
      if(next.env!=null) envLive=next.env;
      if(next.recompute) compute();
      if(!playing) staticFull(); },
    play: play,
    pause: pause,
    // Drive the animation to an arbitrary point in the mission and repaint the LIVE canvas —
    // the hook for scroll-linked scrubbing or a host progress slider.
    //   v.seek(0.42)                 → 42% through the loop (matches telemetry's `progress`)
    //   v.seek(3200, {index:true})   → absolute sample index (0..lastHead())
    // Stops playback first: a running rAF frame would overwrite the seek on the very next tick.
    // Fires onTelemetry for the sought frame so a host HUD stays in sync while scrubbing.
    // Returns the resolved head index. Call play() to hand control back to the loop.
    seek: function(t, opts){
      var total=lastHead(),
          head=(opts&&opts.index)?Math.round(t||0):Math.round((t||0)*total);
      head=head<0?0:head>total?total:head;
      if(playing){ playing=false; caf(rafId); rafId=null; }   // inline (not pause()) — pause() repaints lastHead first
      drawFrame(head, camYaw, true);                          // drawFrame sets telHead
      fireTelemetry(head);
      return head; },
    resize: resize,                                   // resize(cssW, cssH[, dpr])
    // Paint one static full frame (last head, current camera) into an arbitrary 2D context — studio PNG.
    snapshot: function(targetCtx, w, h, opts){ renderFrameFn(targetCtx, w, h, assign({full:true}, opts||{})); },
    // Paint an arbitrary frame: opts {head, phi, grow, transparent, env, now, zoom, panX, panY, launch,
    //   fleetTrail (escort trail length ×, overrides P.trailLen; 0 = none), fleetAlpha (escort opacity 0..1)} — studio video export.
    renderFrame: renderFrameFn,
    // Geometry access for studio SVG export (world→screen). project(pt)=getProjector(...)(pt).
    // cam {zoom,panX,panY} optionally overrides the live camera (studio solves the push-back camera path with it).
    getProjector: function(w, h, phi, cam){ phi=phi!=null?phi:camYaw; if(!cam) return projector(w, h, phi);
      var z0=zoom,px0=panX,py0=panY; if(cam.zoom!=null)zoom=cam.zoom; if(cam.panX!=null)panX=cam.panX; if(cam.panY!=null)panY=cam.panY;
      try{ return projector(w, h, phi); } finally{ zoom=z0; panX=px0; panY=py0; } },
    satPlot: satPlot,                                 // world position of trajectory sample i (applies orbit-mode magnify)
    lastHead: lastHead,                               // final sample index
    skf: skf,                                         // studio's body-size scale factor skf(W,H)
    setBodyImage: function(which, img, url){ bodyImg[which]=img; bodyData[which]=url||null; if(!playing) staticFull(); },
    getState: function(){ return { P:P, S:S, zoom:zoom, camYaw:camYaw, panX:panX, panY:panY, satPeriod:satPeriod, traj:traj, NOW:NOW, head:telHead, telemetry:telemetry(telHead) }; },
    isPlaying: function(){ return playing; },
    destroy: function(){ pause(); for(var i=0;i<teardown.length;i++) teardown[i](); teardown=[]; }
  };
}

export default { createViewer: createViewer };
if (typeof window !== 'undefined') window.P78Viewer = { createViewer: createViewer };
