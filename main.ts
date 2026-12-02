// Nonogram solver: exact DP line solving + probing + DFS. Deterministic work budgets.
import {mkdirSync,readdirSync,readFileSync,writeFileSync} from 'node:fs';
const U=0,F=1,E=2;
let W=0,H=0,work=0,lim=0,out=false;
let pf,pe,fw,bw,df,rb,ro,cb,co;
const all=n=>new Uint8Array(n).fill(1);
function line(a,c,o){
  const L=a.length,k=c.length,W1=L+1,W2=L+2;
  fw.fill(0);bw.fill(0);
  for(let i=0;i<L;i++){pf[i+1]=pf[i]+(a[i]===F?1:0);pe[i+1]=pe[i]+(a[i]===E?1:0);}
  const ne=(x,y)=>pe[y]-pe[x]===0,nf=(x,y)=>pf[y]-pf[x]===0;
  for(let i=0;i<=L;i++)fw[i]=nf(0,i)?1:0;
  for(let j=1;j<=k;j++){
    const n=c[j-1];
    for(let i=1;i<=L;i++){
      let ok=fw[j*W1+i-1]===1&&a[i-1]!==F;
      const s=i-n;
      if(!ok&&s>=0&&ne(s,i))ok=j===1?fw[s]===1:(s>=1&&a[s-1]!==F&&fw[(j-1)*W1+s-1]===1);
      fw[j*W1+i]=ok?1:0;
    }
  }
  if(fw[k*W1+L]!==1)return false;
  for(let i=0;i<=L;i++)bw[k*W2+i]=nf(i,L)?1:0;
  for(let j=k-1;j>=0;j--){
    const n=c[j];
    for(let i=L-1;i>=0;i--){
      let ok=a[i]!==F&&bw[j*W2+i+1]===1;
      const e=i+n;
      if(!ok&&e<=L&&ne(i,e))ok=j===k-1?bw[k*W2+e]===1:(e<L&&a[e]!==F&&bw[(j+1)*W2+e+1]===1);
      bw[j*W2+i]=ok?1:0;
    }
  }
  df.fill(0,0,L+1);
  for(let j=0;j<k;j++){
    const n=c[j];
    for(let s=0;s+n<=L;s++){
      if(!ne(s,s+n))continue;
      const e=s+n;
      if(!(j===0?fw[s]===1:(s>=1&&a[s-1]!==F&&fw[j*W1+s-1]===1)))continue;
      if(!(j===k-1?bw[k*W2+e]===1:(e<L&&a[e]!==F&&bw[(j+1)*W2+e+1]===1)))continue;
      df[s]++;df[e]--;
    }
  }
  let run=0;
  for(let i=0;i<L;i++){
    run+=df[i];
    if(a[i]===F){o[i]=F;continue;}
    if(a[i]===E){o[i]=E;continue;}
    const f=run>0;
    let e=false;
    for(let j=0;j<=k;j++)if(fw[j*W1+i]===1&&bw[j*W2+i+1]===1){e=true;break;}
    if(!f&&!e)return false;
    o[i]=f&&e?U:(f?F:E);
  }
  return true;
}
// 'v' solved, 's' stuck, 'c' contradiction, 'x' budget out.
function prop(g,rows,cols,dr,dc){
  for(let more=true;more;){
    more=false;
    for(let y=0;y<H;y++){
      if(!dr[y])continue;dr[y]=0;
      let u=0;const b=y*W;
      for(let x=0;x<W;x++){rb[x]=g[b+x];if(rb[x]===U)u++;}
      if(!u)continue;
      if(++work>lim){out=true;return 'x';}
      if(!line(rb,rows[y],ro))return 'c';
      for(let x=0;x<W;x++)if(ro[x]!==rb[x]){g[b+x]=ro[x];dc[x]=1;more=true;}
    }
    for(let x=0;x<W;x++){
      if(!dc[x])continue;dc[x]=0;
      let u=0;
      for(let y=0;y<H;y++){cb[y]=g[y*W+x];if(cb[y]===U)u++;}
      if(!u)continue;
      if(++work>lim){out=true;return 'x';}
      if(!line(cb,cols[x],co))return 'c';
      for(let y=0;y<H;y++)if(co[y]!==cb[y]){g[y*W+x]=co[y];dr[y]=1;more=true;}
    }
  }
  for(let i=0;i<g.length;i++)if(g[i]===U)return 's';
  for(let y=0;y<H;y++){for(let x=0;x<W;x++)rb[x]=g[y*W+x];if(!line(rb,rows[y],ro))return 'c';}
  for(let x=0;x<W;x++){for(let y=0;y<H;y++)cb[y]=g[y*W+x];if(!line(cb,cols[x],co))return 'c';}
  return 'v';
}
function probe(g,rows,cols){
  let r=prop(g,rows,cols,all(H),all(W));
  if(r!=='s')return r;
  const trial=(cell,v)=>{
    const t=g.slice();t[cell]=v;
    const dr=new Uint8Array(H),dc=new Uint8Array(W);
    dr[(cell/W)|0]=1;dc[cell%W]=1;
    return{g:t,s:prop(t,rows,cols,dr,dc)};
  };
  for(let moved=true;moved;){
    moved=false;
    for(let cell=0;cell<g.length;cell++){
      if(out)return 'x';
      if(g[cell]!==U)continue;
      const a=trial(cell,F),b=trial(cell,E);
      if(out)return 'x';
      if(a.s==='v'){g.set(a.g);return 'v';}
      if(b.s==='v'){g.set(b.g);return 'v';}
      if(a.s==='c'&&b.s==='c')return 'c';
      if(a.s==='c'){g.set(b.g);moved=true;continue;}
      if(b.s==='c'){g.set(a.g);moved=true;continue;}
      let ch=false;
      for(let i=0;i<g.length;i++)if(g[i]===U&&a.g[i]!==U&&a.g[i]===b.g[i]){g[i]=a.g[i];ch=true;}
      if(ch){
        r=prop(g,rows,cols,all(H),all(W));
        if(r!=='s')return r;
        moved=true;
      }
    }
  }
  return 's';
}
function branch(g){
  let best=-1,bn=1e9;
  for(let y=0;y<H;y++){let n=0,f=-1;for(let x=0;x<W;x++)if(g[y*W+x]===U){n++;if(f<0)f=y*W+x;}if(n&&n<bn){bn=n;best=f;}}
  for(let x=0;x<W;x++){let n=0,f=-1;for(let y=0;y<H;y++)if(g[y*W+x]===U){n++;if(f<0)f=y*W+x;}if(n&&n<bn){bn=n;best=f;}}
  return best;
}
function dfs(g,rows,cols,d,dr,dc){
  if(out)return null;
  let r=prop(g,rows,cols,dr,dc);
  if(r==='v')return g;
  if(r==='c'||r==='x')return null;
  if(d<=2){
    r=probe(g,rows,cols);
    if(r==='v')return g;
    if(r==='c'||r==='x')return null;
  }
  const cell=branch(g);
  if(cell<0)return null;
  for(const v of[F,E]){
    const t=g.slice();t[cell]=v;
    const dr2=new Uint8Array(H),dc2=new Uint8Array(W);
    dr2[(cell/W)|0]=1;dc2[cell%W]=1;
    const s=dfs(t,rows,cols,d+1,dr2,dc2);
    if(s)return s;
    if(out)return null;
  }
  return null;
}
function solve(w,h,rows,cols){
  W=w;H=h;work=0;out=false;
  const L=Math.max(w,h);
  let K=0;
  for(const c of rows)K=Math.max(K,c.length);
  for(const c of cols)K=Math.max(K,c.length);
  pf=new Int32Array(L+1);pe=new Int32Array(L+1);
  fw=new Uint8Array((K+1)*(L+1));bw=new Uint8Array((K+1)*(L+2));
  df=new Int32Array(L+1);
  rb=new Int8Array(w);ro=new Int8Array(w);cb=new Int8Array(h);co=new Int8Array(h);
  lim=120000;
  const g=new Int8Array(w*h);
  const s=dfs(g,rows,cols,0,all(H),all(W));
  const f=s||g;
  let t='';
  for(let y=0;y<h;y++){for(let x=0;x<w;x++)t+=f[y*w+x]===F?'#':'.';t+='\n';}
  return t;
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input';
const O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const d of readdirSync(I,{withFileTypes:true}).filter(d=>d.isDirectory()).map(d=>d.name).sort()){
  const t=readFileSync(I+'/'+d+'/puzzle.txt','utf8').trim().split('\n');
  const [w,h]=t[0].split(' ').map(Number);
  const cl=s=>s.trim()==='0'?[]:s.trim().split(/\s+/).map(Number);
  const rows=t.slice(1,1+h).map(cl),cols=t.slice(1+h,1+h+w).map(cl);
  mkdirSync(O+'/'+d,{recursive:true});
  writeFileSync(O+'/'+d+'/solution.txt',solve(w,h,rows,cols));
}
