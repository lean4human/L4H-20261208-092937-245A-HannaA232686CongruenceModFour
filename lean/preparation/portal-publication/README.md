# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s modulo 4 conjecture for OEIS A232686

## Original statement

    Let $A(x)$ be the unique rational formal power series with $A(0)=1$ that satisfies
    
    $$
    A'(x)=\bigl(A(xA'(x))\bigr)^2.
    $$
    
    For $n\geq 0$, put $a(n)=n!\,[x^n]A(x)$. Prove that these coefficients are integers and that
    
    $$
    a(n)\equiv 0\pmod{4}\qquad\text{for every }n\geq 4.
    $$

## Source or original work

    Paul D. Hanna’s OEIS entry A232686 lists the modulo 4 assertion under CONJECTURES in revision 16, dated 7 December 2013.

## Definitions and assumptions

    The indices lie in $\mathbb{N}=\{0,1,2,\ldots\}$ and $A(x)\in\mathbb{Q}[[x]]$. The derivative $A'$ is formal. The series $xA'(x)$ has zero constant coefficient, so the substitution is defined coefficient by coefficient.
