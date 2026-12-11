# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s Thue–Morse congruence for the cubed binary product

## Original statement

    Define the integers \(a(n)\) by
    \[
    A(x)=\sum_{n=0}^{\infty}a(n)x^n=\prod_{j=0}^{\infty}(1-x^{2^j})^3.
    \]
    Let \(s_2(n)\) count the ones in the binary expansion of \(n\). Set \(t(n)=1+(s_2(n)\bmod 2)\), the Thue–Morse sequence with values one and two listed as OEIS A001285.
    
    Prove that for every integer \(n\ge 0\),
    \[
    a(3n)\equiv t(n)\pmod{3}.
    \]

## Source or original work

    Paul D. Hanna, OEIS entry A373308, June 20, 2024. First conjecture in the Comments section, in its second paragraph. See also the Offset section and the first two equations in the Formula section.

## Definitions and assumptions

    The product is taken in \(\mathbb{Z}[[x]]\). For each fixed degree, the coefficient stabilizes in the finite partial products.
