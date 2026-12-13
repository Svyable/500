// Exact BigInt finite checks; no floating-point or LP solver used.
// Projection bounds rely on the already proved signed census/projection lemmas;
// this checker is not the code-level Lean composition.
const check=(x,m)=>{if(!x)throw Error(m)};
function binom(n,k){let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r;}
function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function projection(n){const k=Math.floor(n/3)+1,N=BigInt(n),p2=2n**N,p3=3n**N,den=3n**BigInt(k);
const rhs=32n*p3*p3, fac=N*p2*p2;
let l=isqrt(rhs/fac);if(fac*l*l<rhs)l++;
const u=(2n*p3)/p2;
check(l>0n&&fac*(l-1n)**2n<rhs&&fac*l*l>=rhs&&l<=u,"integer threshold");
let A=0n,B=8n*p2*den;for(let j=0;j<=k;j++){if(j===4)continue;const w=BigInt(j-4)*binom(n,j);A+=w*(j<4?den:3n**BigInt(k-j));B-=w*den;}
const C=-8n*p3*den,q=m=>A*m*m+B*m+C;
check(q(l)>0n&&q(u)>0n&&(A<=0n||2n*A*l+B>=0n),"quadratic certificate "+n);
return [n,k,l.toString(),u.toString(),A.toString(),B.toString(),C.toString()]}
function orbit(f,g,h){const s=(u,i)=>(u>>i)&1?1:-1;let v=[0,0,0,0];for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(let z=0;z<3;z++){const i=x===y&&y===z?0:(x===y||x===z)?1:y===z?2:3;v[i]+=s(f,x)*s(g,y)*s(h,z)*(i===0?4:i===1?1:2)}return v;}
function walsh(){for(let f=0;f<8;f++)for(let g=0;g<8;g++)for(let h=0;h<8;h++){const v=orbit(f,g,h);check(Math.abs(-v[1]+v[2]+v[3])<=12,"dual");}
const atoms=[[7,7,7],[7,3,3],[3,7,4],[3,3,4]],want=[[12,12,12,12],[12,-4,12,-4],[-12,-4,4,4],[-4,-4,-4,12]];check(atoms.every((a,i)=>orbit(...a).every((v,j)=>v===want[i][j])),"atom table");return 512}
function tensor(k){const P=[[0,3],[3,0],[0,7],[0,10],[4,3],[3,7],[7,0],[3,10],[7,3],[4,10],[10,0],[7,7],[10,3],[7,10],[10,7],[14,0],[14,3]];
let T=[[0,0]];for(let i=0;i<k;i++)T=T.flatMap(([w,v])=>P.map(([a,b])=>[64*w+a,64*v+b]));
const card=f=>new Set(T.map(f)).size;
const r=[card(([w,v])=>2*w+v),card(([w,v])=>w),card(([w,v])=>v),card(([w,v])=>w+v)];
check(r[0]===17**k&&r[1]===6**k&&r[2]===4**k&&r[3]===6**k,"tensor");return r}
const rows=Array.from({length:48},(_,i)=>projection(i+25));
console.log("projection certificates",rows.length);
console.log("Walsh atoms and dual",walsh());
console.log("three-pool tensor sizes",[1,2,3].map(tensor));
