# Separation monotonicity: written proof

Source inspiration: https://hexagonmath.org/api/v1/works/2612.03328v1/source?path=main.tex

For a>=2 let s+log s=a, so s>1. Define A=integral_0^s t^2 exp(t-a)/sinh(pi t)^2 dt and B=integral_s^infty t/sinh(pi t)^2 dt. Then Q(1,a)=2 pi exp(a/4)(A+B). The moving boundary terms cancel since s exp(s-a)=1; hence Q'= (pi/2) exp(a/4)(B-3A).

Put F=s/sinh(pi s)^2. Since t/sinh(pi t) decreases on positive t, A>=F integral_0^s exp(t-s) dt=F(1-exp(-s))>F/2. For u>=0, sinh(pi(s+u))>=exp(pi u)sinh(pi s), hence B<=F integral_0^infty (1+u/s)exp(-2pi u)du=F(1/(2pi)+1/(4pi^2 s))<F/2, using s>1 and pi>3. Thus Q'<0 for all a>=2. Together with HEXAGON-V-MONOTONICITY.md this proves the written extremal theorem Q(v,R)<=Q(1,2) for v>=1,R>=2v. The exact constant is the envelope integral at (1,2), not a rounded decimal. No numerical enclosure, Lean verification or CI claimed. This is an auxiliary scalar theorem, not an improvement to Kim's main theorem.
