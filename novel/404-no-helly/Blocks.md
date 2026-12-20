# Scaling every simultaneous least period

For a nonempty family of integer tiles replace each point $a$ by the
interval $[ma,ma+m-1]$, with the same positive integer $m$ throughout.
For every positive $P$, the new family admits a common complement of
least period $mP$ if and only if the original admits one of least period $P$.
No coprimality condition is needed.

The forward construction takes a complement $C$ to $mC$. Conversely, fix
one enlarged tile and a complement $D$. The length-$m$ intervals in the
tiling partition the line. If one starts at $t$, coverage at $t+m$ and
$t-1$, together with disjointness, forces starts at $t+m$ and $t-m$.
Every start thus belongs to a single residue class. As the starts are
$ma+d$, every $d$ in $D$ belongs to that class too.

Fix $c$ in $D$. Reading the tiling at $c+mt$ gives a unique representation
of $t$ by the original tile and $C=(D-c)/m$. The same $c$ works for all
tiles. Every period of $D$ is divisible by $m$, and $ms$ is a period of
$D$ exactly when $s$ is a period of $C$.

Applying this to the [six-point obstruction](README.md) gives, at **each
fixed size divisible by six**, arbitrarily large families where every
proper subfamily works at a prescribed least period and the full family
fails. The prescribed period may vary with the family. The argument makes
no assertion about other sizes or historical priority.

In Blocks.lean, transfer proves the equivalence and multiples proves the
family theorem. Run bash check.sh for Lean and kernel replay. Comparator
checks the underlying six-point result only. AI-assisted.
