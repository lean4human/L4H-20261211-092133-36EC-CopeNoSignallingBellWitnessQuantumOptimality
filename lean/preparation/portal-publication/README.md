# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Are no-signalling-optimal Bell inequalities also quantum-optimal under detector loss?

## Original statement

    Fix a bipartite Bell scenario with $m_A,m_B\ge 2$ measurement inputs and two successful outputs per party. Let $D_\eta$ be the independent detector-loss map with common efficiency $\eta\in[0,1]$. Its output alphabet for each party is $\{0,1,F\}$. Let $\mathcal{NS}$ be the binary-output no-signalling polytope, $\mathcal Q$ the set of binary-output tensor-product quantum correlations, and $\mathcal L$ the local polytope on the enlarged output alphabets. Write $\langle s,q\rangle=\sum_{x,y,a',b'}s^{xy}_{a'b'}q(a',b'\mid x,y)$. Define
    $$\eta^*=\inf\{\eta\in[0,1]:\exists p\in\mathcal{NS},\ D_\eta p\notin\mathcal L\},\qquad
    \eta_c=\inf\{\eta\in[0,1]:\exists p\in\mathcal Q,\ D_\eta p\notin\mathcal L\}.$$
    
    Suppose a fixed Bell inequality $\langle s,q\rangle\le k$ is valid for every $q\in\mathcal L$ and there is a fixed vertex $p^{\mathrm{NS}}\in\mathcal{NS}$ such that
    $$\forall\eta\in(\eta^*,1],\qquad \langle s,D_\eta p^{\mathrm{NS}}\rangle>k.$$
    
    Must this same inequality be optimal for quantum correlations in every such scenario? That is, does the hypothesis imply
    $$\forall\eta\in(\eta_c,1]\ \exists p^{\mathrm Q}\in\mathcal Q,\qquad
    \langle s,D_\eta p^{\mathrm Q}\rangle>k?$$
    The correlation $p^{\mathrm Q}$ may depend on $\eta$. The coefficients $s$ and bound $k$ are fixed throughout.

## Source or original work

    Thomas Cope, The Binary-Outcome Detection Loophole, New Journal of Physics, volume 23, article 073032, 2021. Page six, Comparison to Quantumly Realisable Thresholds, opening paragraph. Pages two and three give the definitions, including the third equation for detector loss.

## Definitions and assumptions

    A binary-output table is no-signalling if it is nonnegative, sums to one at each input pair, and each marginal is independent of the other party's input. Each detector succeeds independently with probability $\eta$, and $F$ denotes failure. For $a,b\in\{0,1\}$ the loss map is
    $$
    \begin{aligned}
    (D_\eta p)(a,b\mid x,y)&=\eta^2 p(a,b\mid x,y),\\
    (D_\eta p)(F,b\mid x,y)&=\eta(1-\eta)p_B(b\mid y),\\
    (D_\eta p)(a,F\mid x,y)&=\eta(1-\eta)p_A(a\mid x),\\
    (D_\eta p)(F,F\mid x,y)&=(1-\eta)^2 .
    \end{aligned}
    $$
    Here $p_A$ and $p_B$ are the successful-output marginals of $p$. The local polytope $\mathcal L$ is the convex hull of deterministic response pairs $x\mapsto a'(x)$ and $y\mapsto b'(y)$ with values in $\{0,1,F\}$. The set $\mathcal Q$ consists of the Born probabilities of bipartite states and local binary POVMs in finite-dimensional complex tensor-product spaces, with no fixed dimension bound. A pure state suffices because mixed states can be purified by enlarging one local space. The loss map preserves convex combinations, and further independent erasure preserves locality. Thus the source's minimum of the individual no-signalling vertex thresholds equals the infimum defining $\eta^*$ here.
