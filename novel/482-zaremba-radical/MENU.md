# Multi-numerator descent

For k,t ≥ 2 put M = tk + 2j, where j is the strict integer cut from [the exact residue theorem](EXACT.md). Fix any coefficient bound C ≥ 1. At the input A/(tq), consider all outputs B/q obtained by

$$
B \equiv (aA+b)(cA+d)^{-1}\pmod q,
\qquad |a|,|b|,|c|,|d|\le C.
$$

Require cA+d invertible modulo q and 0 < B < q coprime to q. No determinant restriction is imposed. The rule may select the best available coefficients separately on each input.

## Exact obstruction at fixed k and t

**The worst input still has best available output digit M.** Even after imposing any lower cutoff N on q, the maximum over allowed inputs of the minimum over this menu of the largest output digit is M.

The upper bound follows by choosing the residue itself. For the lower bound, [Transfer.menu_obstruction](Transfer.lean) supplies a single q > N and reduced input with digits ≤ k. Its residue attains M and every allowed output has some digit ≥ M. Thus increasing a fixed coefficient budget, including one depending on k and t, cannot improve the worst case. The theorem covers every fixed finite list of such maps.

### Two independent tails

Prescribe a positive modulus D and x coprime to tD. Use LocalLift.liftWord and the returning block [1,k] to obtain independent tails u/(tV) and s/(tR) with arbitrarily large V,R, each divisible by D. Require u ≡ 1 and s ≡ x modulo D, with u > jV and s > jR. The quadratic invariant from the one-tail proof ensures both inequalities.

Reverse the first word, append k, then the second word. Its denominator is tq with

$$
q=(ktR+s)V+Ru.
$$

For one choice W of the sign of A, the determinant gives WV ≡ R and Wu ≡ −(ktR+s) modulo q. In particular W ≡ −x modulo D. Swapping the tails replaces W by its inverse. The aligned-frame argument forces a digit at least M in each of the four signed residue and inverse choices. This is Transfer.prescribed_peak.

### Why the menu collapses

Take a prime x > C+t+1. Choose D divisible by every positive integer through Cx+C that is coprime to x, with x not dividing D. For example take their product. At the prescribed input each form reduces modulo D to a signed sum of ax and b for 0 ≤ a,b ≤ C. When both coefficients are positive, its absolute value lies between 2 and Cx+C and is coprime to x. Thus the form is a nonunit. Pure multiples with coefficient greater than one are nonunits too. Both forms in a valid ratio must be units, leaving only ±1 and ±A for each. Their ratios give ±1, ±A or ±A inverse. The constants have large digits when q is large.

## How much coefficient growth can suffice?

Transfer.square_escape treats q = L² a power of two, L ≥ 4. Here t = 2 and **k = q/2 − 1 grows**. A sharp input has residue 1 and output digit q. Yet a digit-five output exists with coefficient height ≤ 6L, and every digit-five choice has q < 28C². Thus the least height on these inputs is of order √q.

* For the lower bound, at residue 1 each form represents a signed integer of magnitude at most 2C. The Euclidean gap for any digit-five B/q requires q < 7 times the product of those magnitudes.
* For the upper bound choose a digit-five numerator using the existing power-of-two theorem. Stop its Euclidean algorithm where the coefficient first crosses L. The preceding two coefficient magnitudes are at most L and coprime, so one is odd. Its corresponding remainder is at most 6L. This gives a ratio of constants whose denominator is invertible. This argument is existential and uses a good numerator already known for this family.

## Finite check and scope

At A = 26093, tq = 42228, t = k = C = 2, the six unit outputs have minimum peak 6. Outside the menu, 5677/21114 has peak 3. Run `python3 -B replay_menu.py` for the direct check or `bash check.sh` for the Lean build and full replay.

This leaves unrestricted numerator selection, growing heights in the fixed-alphabet problem, and Zaremba's conjecture unresolved. No priority claim is made.
