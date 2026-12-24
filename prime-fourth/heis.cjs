// Independent adversarial checks, transcribed and adapted for Node.
'use strict';
const assert = require('node:assert/strict');

function matrix(p) {
  const mod = x => (x % p + p) % p, h = (p+1)/2, n = p**4;
  const pack = (x,y,c,z) => mod(x)+p*(mod(y)+p*(mod(c)+p*mod(z)));
  // Matrix coordinates. In Lie coordinates the last entry loses x*y/2.
  const exp = (x,y,c,z) => pack(x,y,c,z+h*x*y);
  const G = Array.from({length:n}, (_,i) =>
    [i%p, Math.floor(i/p)%p, Math.floor(i/p**2)%p, Math.floor(i/p**3)]);
  const mul = G.map(([x,y,c,z]) =>
    Uint16Array.from(G, ([u,v,d,t]) => pack(x+u,y+v,c+d,z+t+x*v)));
  const inv = G.map(([x,y,c,z]) => pack(-x,-y,-c,x*y-z));
  const log = G.map(([x,y,c,z]) => mod(z-h*x*y));
  const A = Array.from({length:p}, (_,i) => i), cnt = new Uint16Array(n);
  let groups = 0, pairs = 0;
  for (const X of [0,1]) for (const Y of X ? A : [1])
  for (const C of A) for (const Z of A) {
    groups++;
    const b = i => mod(X*G[i][1]-Y*G[i][0]);
    const H = A.map(a => exp(a*X,a*Y,a*C,a*Z)), seen = new Uint8Array(n), reps = [];
    for (let i=0;i<n;i++) if (!seen[i]) {
      const coset = H.map(a => mul[a][i]);
      for (const x of coset) seen[x] = 1;
      const u = mod(Z+b(i));
      assert.equal(log[mul[mul[inv[i]][H[1]]][i]], u);
      reps.push({i,u,coset});
    }
    assert.equal(reps.length, p**3);
    for (const a of reps) for (const d of reps) {
      pairs++;
      for (const i of a.coset) for (const j of d.coset) cnt[mul[inv[i]][j]]++;
      const r = mul[inv[a.i]][d.i], [x,y,c] = G[r], s = mod(h*(a.u+d.u));
      for (const t of A) {
        const g = exp(x+t*X,y+t*Y,c+t*C,log[r]+t*s);
        assert.equal(cnt[g], p);
        assert.equal(b(g), mod(d.u-a.u));
        cnt[g]=0;
      }
    }
  }
  assert.equal(groups, p*p*(p+1));
  assert.equal(pairs, groups*p**6);
  return {p,groups,pairs,raw:pairs*p*p};
}

function coeff(p) {
  const mod = x => (x%p+p)%p, inv = [0,1], bin = [[1]];
  for (let i=2;i<p;i++) inv[i]=mod(-Math.floor(p/i)*inv[p%i]);
  for (let d=1;d<p;d++) bin[d] = Array.from({length:d+1}, (_,i) =>
    mod((bin[d-1][i]||0)+(bin[d-1][i-1]||0)));
  let tested=0;
  for (let d=0;d<p;d++) for (let k=0;k<=d;k++) for (let a=0;a<=d;a++) {
    let c=0,q=0,r=1;
    for (let l=0;l<=k;l++) {
      c = mod(c+(l%2 ? -1 : 1)*bin[k][l]*(bin[d-k][a-l]||0));
      q = mod(q+bin[k][l]*r);
      if (l<k) r = mod(-2*r*(a-l)*inv[d-l]);
    }
    assert.equal(mod(bin[d][a]*q), c);
    tested++;
  }
  return tested;
}

function moments(p) {
  // Full finite row tests, with B=p-1, N=p-2, independent of asymptotic cutoffs.
  const B=p-1, N=p-2, width=N+1, num=(B+1)*width;
  assert.ok(p<=11);
  const table = Array.from({length:1<<p}, () => new Int16Array(num));
  for (let m=1;m<(1<<p);m++) {
    const sums = table[m];
    for (let u=0;u<p;u++) if (m&(1<<u)) for (let w=0;w<p;w++) if (m&(1<<w)) {
      const X=(p+w-u)%p, Y=(w+u)%p;
      for (let k=0,a=1;k<=B;k++,a=a*X%p)
        for (let j=0,b=a;j<=N;j++,b=b*Y%p) sums[k*width+j]+=b;
    }
    for (let i=0;i<num;i++) sums[i]%=p;
  }
  let tested=0, count=0, k0=0, all=0;
  const sets=new Int32Array(B);
  function rec(d,r) {
    if (d===p) {
      if (!r) return;
      tested++;
      for (let i=0;i<num;i++) {
        let s=0;
        for (let j=0;j<r;j++) s+=table[sets[j]][i];
        if (s%p) return;
        if (i===0) count++;
        if (i===N) k0++;
      }
      all++;
      assert.equal(r,1);
      assert.equal(sets[0],(1<<p)-1);
      return;
    }
    rec(d+1,r);
    for (let i=0;i<r;i++) {
      sets[i]|=1<<d;
      rec(d+1,r);
      sets[i]^=1<<d;
    }
    if (r<B) {
      sets[r]=1<<d;
      rec(d+1,r+1);
      sets[r]=0;
    }
  }
  rec(0,0);
  assert.equal(all,1);
  return {p,B,N,tested,count,k0,all};
}

const lines=[3,5].map(matrix);
const polynomial=[3,5,7,11,13,17,19,23,29,31,37,41,43].map(coeff).reduce((a,b)=>a+b,0);
const families=[3,5,7,11].map(moments);
assert.equal(polynomial,97914);
assert.equal(families.reduce((s,f)=>s+f.tested,0),4217947);
console.log(JSON.stringify({lines,polynomial,families},null,2));
