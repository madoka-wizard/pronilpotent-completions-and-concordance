# Proof map

[Paper](../paper/pronilpotent.pdf) · [Lean statements](../Parafree/MainResults.lean) · [Axiom audit](../Audit.lean)

## Theorems and corollaries

The first column links to the statement in the manuscript. The last column gives the declaration in `Parafree.Paper`. Open the linked proofs to inspect the hypotheses.

| Paper | Formal statement and scope | Lean |
| --- | --- | --- |
| [A](../paper/pronilpotent.tex#L434) | Both dimensions, the rank of second homology, freeness for subgroups and vanishing with arbitrary coefficients | [`theoremA`](../Parafree/HmlTheoremA.lean#L21) |
| [A.1](../paper/pronilpotent.tex#L453) | Orr's space and a bouquet of two-spheres, via a weak equivalence on Kan loop groups | [`corollaryA1`](../Parafree/HmlTheoremA.lean#L30) |
| [B](../paper/pronilpotent.tex#L467) | The cover in (i) and all the subgroup conclusions in (ii), with a simplicial classifying space | [`theoremB`](../Parafree/HmlTheoremB.lean#L33) |
| [B.1](../paper/pronilpotent.tex#L511) | Howson's property at arbitrary rank, plus hyperbolicity, biautomaticity and integral linearity for finitely generated groups | [`corollaryB1`](../Parafree/HmlCorollaryBOne.lean#L498) |
| [B.2](../paper/pronilpotent.tex#L530) | Finite classifying space, integral cohomological dimension at most two and integral homology vanishing from degree two | [`corollaryB2`](../Parafree/HmlTheoremB.lean#L95) |
| [C](../paper/pronilpotent.tex#L578) | Finite coefficients in (i) and the maps from noncyclic maximal abelian subgroups in (ii) | [`theoremC`](../Parafree/HmlTheoremC.lean#L56), [`theoremC_ii`](../Parafree/HmlDeltaTheoremCii.lean#L305) |
| [C.1](../paper/pronilpotent.tex#L603) | Torsion-free second homology, exterior powers and unique divisibility in higher degrees | [`corollaryC1`](../Parafree/HmlCorollaryCOne.lean#L79) |
| [D](../paper/pronilpotent.tex#L628) | Equivalence of vanishing of second homology for finitely generated residually torsion-free nilpotent groups of the same genus | [`theoremD`](../Parafree/HmlTheoremD.lean#L450) |
| [E](../paper/pronilpotent.tex#L662) | Finite model and homology of the residual quotient, finite normal generation, commutator equality and both kernels | [`theoremE`](../Parafree/HmlTheoremB.lean#L128), [group argument](../Parafree/HmlTheoremE.lean#L76) |
| [E.1](../paper/pronilpotent.tex#L680) | Vogel localization in the simplicial model, embeddings and homology for both closures | [`corollaryE1`](../Parafree/HmlVogelCorollary.lean#L208) |
| [F](../paper/pronilpotent.tex#L695) | Partial. Decision procedure, geometric converse with peripheral data, exterior groups, compact construction and asphericity | [`theoremF_i_algebra`](../Parafree/HmlFConsequences.lean#L33), [`theoremF_i_converse`](../Parafree/LinkApplications.lean#L52), [`theoremF_ii_compact`](../Parafree/HmlCompactTheoremF.lean#L47) |
| [F.1](../paper/pronilpotent.tex#L731) | Open. Bounding surfaces with trivial normal push-off and relative smooth concordance | No declaration |
| [G](../paper/pronilpotent.tex#L762) | Partial. Ribbon group construction, indecomposability, surgery quotients and an obstruction for diagrams | [`theoremG_i_indecomposable`](../Parafree/HmlRibbonSplitting.lean#L60), [`theoremG_iii_obstruction`](../Parafree/HmlGConsequences.lean#L93) |

## Conventions and models

- [Lower central series](../Parafree/Basic.lean). The term at index $n$ in Lean is $\gamma_{n+1}G$. The [inverse limit](../Parafree/ProLimit.lean) consists of compatible coordinates. In contrast, the hypothesis [`Genus`](../Parafree/HmlResidual.lean) asks for a separate abstract isomorphism at each stage. The quantifiers in D start at $\gamma_2$.
- [Homology and dimension](../Parafree/HmlMain.lean). The integral homology groups are Mathlib group homology objects. `IsZero` expresses vanishing in the module category. `Subsingleton` expresses vanishing of the underlying group. `HasProjectiveDimensionLT` uses a strict bound, so the bound in B(ii) is written with $3$. In A, functions $\mathbb N \to X$ index the free basis and `Finsupp` gives the direct sum.
- [Orr's space](../Parafree/HmlWeakAOne.lean#L259). The comparison in A.1 is a morphism inducing bijections on all homotopy groups of the two loop groups. The [finite model](../Parafree/HmlAsphericalBase.lean#L700) in B and E uses a free simplicial action with finite quotient, a lifting property, exhaustion and contractions on finite pieces.
- [The free pro-$p$ group](../Parafree/HmlAdicFree.lean). At infinite rank the basis converges to the identity. The paper uses right modules. Lean uses left representations, with the corresponding right action $m \cdot g = g^{-1}m$. No continuity of the module action is assumed. The inclusion map in C(ii) is injective in degree two and bijective from degree three onward.
- [Closures](../Parafree/HmlLevine.lean). The group statement of E applies to every model of either universal property. [The localization argument](../Parafree/HmlVogelCorollary.lean) constructs an explicit model and compares every simplicial model satisfying locality and the stated exhaustion condition.

## Intermediate results

| Paper | Proof in Lean |
| --- | --- |
| [2.1](../paper/pronilpotent.tex#L816) | [Cyclic centralizers](../Parafree/ProCentral.lean), finite projection and pro-$p$ realization in the [homology audit](../scripts/audits/HomologyAudit.lean) |
| [2.2](../paper/pronilpotent.tex#L899) | [Character and finite division data](../Parafree/HmlSliceLemmaTwo.lean) |
| [2.3](../paper/pronilpotent.tex#L918) | [Tree action](../Parafree/HmlStarCosets.lean) and [choice of division ring](../Parafree/HmlLinnellLemmas.lean) |
| [2.4](../paper/pronilpotent.tex#L1033) | [Cyclic covers](../Parafree/HmlHatProposition.lean) |
| [2.5](../paper/pronilpotent.tex#L1091) | [Baumslag's group and surface groups](../Parafree/HmlBaumslagEmbedding.lean) |
| [3.1](../paper/pronilpotent.tex#L1132) | [Projective dimension after descent](../Parafree/HmlRelativeBound.lean) |
| [3.2](../paper/pronilpotent.tex#L1187) | [The span of the derivation](../Parafree/HmlLemmaThree.lean) |
| [3.3](../paper/pronilpotent.tex#L1213) | [Relative augmentation modules](../Parafree/HmlPropositionThree.lean) |
| [4.1](../paper/pronilpotent.tex#L1305) | [Stabilization of projective submodules](../Parafree/HmlDivisionStabilization.lean) |
| [5.1](../paper/pronilpotent.tex#L1540) | [Homology of finite covers](../Parafree/HmlFiniteCover.lean) and [cohomology](../Parafree/HmlCohomologyProduct.lean) |
| [7.1](../paper/pronilpotent.tex#L1681) | [`proposition71`](../Parafree/HmlHatProposition.lean#L214) and its [finite lifting argument](../Parafree/HmlPropositionSeven.lean) |
| [7.2](../paper/pronilpotent.tex#L1762) | [`remark72`](../Parafree/HmlFibreRemark.lean#L122), the index-$120$ fibre product with second homology of rank $23$ |
| [8.1](../paper/pronilpotent.tex#L1901) | [Fixed vertices](../Parafree/HmlAdicLemmaEight.lean) and [cosets](../Parafree/HmlStarCosets.lean) |
| [8.2](../paper/pronilpotent.tex#L1946) | [Relative projective dimension](../Parafree/HmlDeltaPropositionEight.lean) |
| [9.1](../paper/pronilpotent.tex#L2318) | [`proposition91_group`](../Parafree/LinkApplications.lean#L29). For a free marking inducing an isomorphism on first homology and a finitely generated target with zero second homology, a family dies at every stage exactly when it dies in the acyclic closure. The geometric identification of the marking and extended longitudes is outside this statement. |
| [9.2](../paper/pronilpotent.tex#L2341) | [`proposition92`](../Parafree/LowerCentralLength.lean#L65). A leading Magnus word detects strict descent at each finite stage for $m\ge 2$. Theorem E gives stabilization at $\omega$. The proof treats ranks zero and one separately. |
| [9.3](../paper/pronilpotent.tex#L2410) | [`lemma93`](../Parafree/HmlRibbonBlock.lean#L337), cyclicity of free images via affine representations |
| [9.4](../paper/pronilpotent.tex#L2634), [9.5](../paper/pronilpotent.tex#L2695), [9.6](../paper/pronilpotent.tex#L2756), [9.7](../paper/pronilpotent.tex#L2796), [9.8](../paper/pronilpotent.tex#L2828) | Open. Finite-cover torsion, lifted axes, bounded cycles, conjugacy and the trace argument |

## Scope of the topological applications

### Theorem F

**Part (i).** [`decideMilnor_spec`](../Parafree/HmlDecision.lean) proves correctness of the simultaneous decision procedure on the diagram data, including repeated indices. The [algebraic criterion](../Parafree/HmlFConsequences.lean) gives Levine data and vanishing of the model Orr class. The [geometric converse](../Parafree/HmlGeometricConverse.lean) applies to a round concordance with a sublink at the upper end. A peripheral marking at the lower end gives the [diagram conclusion](../Parafree/HmlFromDiagram.lean). In [`theoremF_i_of_realization`](../Parafree/LinkApplications.lean#L60), constructing that concordance from Levine data is still an explicit premise. The comparison with the classical geometric invariants remains to be supplied.

**Part (ii).** [`theoremF_ii_group`](../Parafree/HmlRoundLink.lean) supplies the group conditions for links with normal coordinates. [`theoremF_ii_compact`](../Parafree/HmlCompactTheoremF.lean) constructs a compact ambient space with the specified map on exterior groups. A proof that the ambient space is a smooth five-ball is missing. The [surgery implication](../Parafree/HmlSurgeryToSlice.lean) has explicit geometric hypotheses. The [standard example](../Parafree/HmlStandardTheoremF.lean) handles an unknotted sphere in a topological ball.

**Part (iii).** [`theoremF_iii_aspherical`](../Parafree/HmlFConsequences.lean) proves the asphericity input. The passage to locally flat PL slicing remains open.

### Theorem G

**Part (i).** The [ribbon construction](../Parafree/HmlRibbonGroups.lean) gives a group of corank one and its parafree residual quotient. The [splitting argument](../Parafree/HmlRibbonSplitting.lean) rules out a nontrivial free product decomposition. Realization as a homology handlebody and the one-ended conclusion remain open.

**Parts (ii) and (iii).** [Surgery stages](../Parafree/HmlGConsequences.lean) follow from Milnor vanishing. For a two-component diagram, corank one of its surgery group obstructs the homology boundary property. The construction of the infected links, the obstruction over the entire homology cobordism class and the conclusion about locally flat concordance remain open.
