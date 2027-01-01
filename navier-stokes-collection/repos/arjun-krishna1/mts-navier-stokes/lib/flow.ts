// A 2D incompressible velocity solver for illustration, using a stable-fluids
// semi-Lagrangian advection step and a pressure projection. This is a finite
// discretization with numerical diffusion, not evidence about 3D singularities.
export class Flow {
  n: number; size: number;
  u: Float32Array; v: Float32Array; u0: Float32Array; v0: Float32Array;
  p: Float32Array; div: Float32Array;
  constructor(n = 56) {
    this.n = n; this.size = (n+2)*(n+2);
    this.u = new Float32Array(this.size); this.v = new Float32Array(this.size);
    this.u0 = new Float32Array(this.size); this.v0 = new Float32Array(this.size);
    this.p = new Float32Array(this.size); this.div = new Float32Array(this.size);
  }
  index(x: number,y: number) { return x+(this.n+2)*y; }
  boundary(b: number,x: Float32Array) {
    const n = this.n;
    for(let i=1;i<=n;i++) {
      x[this.index(0,i)] = b===1 ? -x[this.index(1,i)] : x[this.index(1,i)];
      x[this.index(n+1,i)] = b===1 ? -x[this.index(n,i)] : x[this.index(n,i)];
      x[this.index(i,0)] = b===2 ? -x[this.index(i,1)] : x[this.index(i,1)];
      x[this.index(i,n+1)] = b===2 ? -x[this.index(i,n)] : x[this.index(i,n)];
    }
    for(const [x1,y1,x2,y2,x3,y3] of [[0,0,1,0,0,1],[0,n+1,1,n+1,0,n],[n+1,0,n,0,n+1,1],[n+1,n+1,n,n+1,n+1,n]]) x[this.index(x1,y1)]=.5*(x[this.index(x2,y2)]+x[this.index(x3,y3)]);
  }
  solve(b:number,x:Float32Array,x0:Float32Array,a:number,c:number) {
    for(let k=0;k<12;k++) {
      for(let j=1;j<=this.n;j++) for(let i=1;i<=this.n;i++) {
        const at=this.index(i,j);
        x[at]=(x0[at]+a*(x[at-1]+x[at+1]+x[at-this.n-2]+x[at+this.n+2]))/c;
      }
      this.boundary(b,x);
    }
  }
  project(u:Float32Array,v:Float32Array) {
    const n=this.n; this.p.fill(0);
    for(let j=1;j<=n;j++) for(let i=1;i<=n;i++) {
      const at=this.index(i,j);
      this.div[at]=-.5*(u[at+1]-u[at-1]+v[at+n+2]-v[at-n-2])/n;
    }
    this.boundary(0,this.div); this.solve(0,this.p,this.div,1,4);
    for(let j=1;j<=n;j++) for(let i=1;i<=n;i++) {
      const at=this.index(i,j);
      u[at]-=.5*n*(this.p[at+1]-this.p[at-1]);
      v[at]-=.5*n*(this.p[at+n+2]-this.p[at-n-2]);
    }
    this.boundary(1,u);this.boundary(2,v);
  }
  sample(field:Float32Array,x:number,y:number) {
    x=Math.max(.5,Math.min(this.n+.5,x));y=Math.max(.5,Math.min(this.n+.5,y));
    const i=Math.floor(x),j=Math.floor(y),sx=x-i,sy=y-j;
    return (1-sx)*((1-sy)*field[this.index(i,j)]+sy*field[this.index(i,j+1)])+sx*((1-sy)*field[this.index(i+1,j)]+sy*field[this.index(i+1,j+1)]);
  }
  stir(x:number,y:number,dx:number,dy:number) {
    const gx=1+x*this.n,gy=1+y*this.n;
    for(let j=Math.max(1,Math.floor(gy-5));j<=Math.min(this.n,gy+5);j++) for(let i=Math.max(1,Math.floor(gx-5));i<=Math.min(this.n,gx+5);i++) {
      const w=Math.exp(-((i-gx)**2+(j-gy)**2)/10),at=this.index(i,j);
      this.u[at]+=dx*w;this.v[at]+=dy*w;
    }
  }
  seed() {
    for(let j=1;j<=this.n;j++) for(let i=1;i<=this.n;i++) {
      const x=i/this.n,y=j/this.n;let vx=0,vy=0;
      for(const [cx,cy,dir] of [[.32,.48,1],[.68,.52,-1]]) {
        const dx=x-cx,dy=y-cy,w=Math.exp(-(dx*dx+dy*dy)*20)*dir;
        vx+=-dy*w*2.8;vy+=dx*w*2.8;
      }
      this.u[this.index(i,j)]=vx;this.v[this.index(i,j)]=vy;
    }
    this.project(this.u,this.v);
  }
  step(viscosity:number,dt=.025) {
    const a=dt*viscosity*this.n*this.n;
    this.u0.set(this.u);this.v0.set(this.v);
    this.solve(1,this.u,this.u0,a,1+4*a);this.solve(2,this.v,this.v0,a,1+4*a);
    this.project(this.u,this.v);this.u0.set(this.u);this.v0.set(this.v);
    for(let j=1;j<=this.n;j++) for(let i=1;i<=this.n;i++) {
      const at=this.index(i,j),x=i-dt*this.n*this.u0[at],y=j-dt*this.n*this.v0[at];
      this.u[at]=this.sample(this.u0,x,y);this.v[at]=this.sample(this.v0,x,y);
    }
    this.project(this.u,this.v);
  }
}
