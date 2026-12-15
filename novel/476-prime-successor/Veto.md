# Online Rota with a linear number of second-round vetoes

For an odd prime p ≥ 7 let n=p+1. Work over **any field of characteristic p**. Fix the first basis in the order presented. After the opponent reveals the second basis, the player can withstand a ban on any **2n−5 entire permutations** of that basis and still win against adaptive later rows. Equivalently at least 2n−4 choices of the second permutation have winning continuations. No later veto or computational efficiency is assumed.

The Lean statements are in [ManyVeto.lean](ManyVeto.lean). The two counts differ by one because the ban must leave an option. In dimension eight the conclusion is twelve choices and eleven vetoes. This strengthens the [one-veto result](SecondVeto.lean) in the indicated range. The statements concern this online game in prime-successor dimension. No priority or optimality claim is made.

## The sparse array argument

Use [the original signed completion strategy](ONLINE.md). Normalize the first basis to the identity. Let B be the matrix of second-basis rows and Y its inverse. Write D(x,i)=B(x,i)Y(i,x). All row and column sums of D equal one. Let S be the support of the score of the two frozen rows. Every member of S has an online continuation by the freezing strategy. The task is to rule out |S|<2n−4.

**Projectors.** [Marked](Marked.lean) retains the actual labels selected at marked positions. A nonzero masked score yields a supported permutation agreeing with all the marks. In particular, if neither order of x,y occurs at i,j then both ordered masks vanish.

**Before flatness.** In the notation of [TwoCounts](TwoCounts.lean), M is the signed one-position off-diagonal count, A the signed transposition count, c=A−2M. These do not depend on the ordered pair of distinct positions, and M is nonzero. [RawMoment](RawMoment.lean) sums the usual two-position expansion with its actual row and column weights. Adding the two orders cancels the antisymmetric term. If both are absent then

    c + M [D(x,i)+D(x,j)+D(y,i)+D(y,j)] = 0.

Set F(x,i)=c+4M D(x,i). The corresponding four-entry sum of F is zero. Its row sums are constant.

**Counting.** Fix i,j and put E(x)=F(x,i)+F(x,j). At most 2|S| ordered pairs of distinct labels have E(x)+E(y) nonzero. A permutation covers its pair and its reversal. If t labels have E nonzero, at least

    n² − (n−t)² − t − t²/2 = t(4n−2−3t)/2

ordered pairs must be covered. Indeed the zero labels account for (n−t)² pairs, nonzero diagonal entries for t, and opposite nonzero values for at most t²/2. For the last bound take a largest nonzero fiber of size q. Each of its members has at most t−q opposite partners, and each other nonzero label at most q. Thus at most 2q(t−q) pairs are opposite. For 2≤t≤n and n≥8, the lower bound is at least 4n−8, since (t−2)(4n−8−3t)≥0. This contradicts 2|S|<4n−8. [Sparse](Sparse.lean) proves this count.

**Use both axes.** Every column pair has at most one row where its sum is nonzero. Inverting the supported permutations gives the same statement for row pairs. For any i,j choose another column k. Outside at most three exceptional rows, all three pair sums vanish. In odd characteristic all three entries there vanish. If a row had nonzero entries at i and j, pairing it with one of those zero rows would give two exceptions. Therefore each row has at most one nonzero entry, and symmetrically each column does too. A second nonzero entry anywhere would violate the same pair condition. Since all row sums agree, F vanishes identically. See [Axis](Axis.lean) and [Collapse](Collapse.lean). Now D is identically one and A=−2M.

## From cancellation to the local three-position obstruction

[Slices](Slices.lean) identifies the sum over permutations assigning a specified label to a specified slot. Flatness makes it zero, so every occupied cell is used at least twice. Under the small-support assumption each slot therefore misses at least two labels, and each label misses a slot.

For labels x,y take a slot i missing x. The ordered two-position mask with x at i vanishes for every other slot. Its formula and c=−4M≠0 force the x/y ratios relative to i to be signs. Multiplying two such ratios gives signs at arbitrary positions.

Choose two labels l,m missing at one slot and a third distinct label. All three ordered tests of [Conflict](Conflict.lean) start with either l or m there. Thus the same three-position contradiction applies using only these two missing labels. [LocalPacket](LocalPacket.lean) makes the localized premise explicit. The resulting zero outside count contradicts twice that count being c. Transport to the original first basis and apply the existing online continuation.

## Replay and scope

Run bash novel/476-prime-successor/check.sh from the repository root. The script checks the original modules and includes the new endpoint in the axiom and proof export lists. The earlier isolated package is unchanged. The general bound does not use an enumeration of Latin squares of order six.
