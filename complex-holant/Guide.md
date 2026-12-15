# Guide to the Holant proofs

[Main statements](Holant/FiniteDomain.lean) · [Manuscript](https://github.com/radomite/algebraic-complexity/blob/157af395e75a6b4ec5f5b9e81bec02abf8222704/holant/complex-holant.pdf)

## A program whose depth depends only on the signatures

[Compilation](Holant/UniformProgram.lean) starts from a fixed finite list $P$ of possible post-compression types. For a domain of size $d$ the [simultaneous choice of types](Holant/FutureAtlas.lean) and [rank bounds](Holant/RankCost.lean) give

$$
 |P|\leq \binom{2d}{d}-1,\qquad
 h \leq \sum_{p\in P} w(\dim p) \leq
 \sum_{r=1}^d \binom{d}{r}^{\!2} w(r),\qquad
 w(r)=2^{r-1}-1 .
$$

Here $h$ counts split and measurement stages. The sum counts occurrences in $P$. The [same weight](Holant/PortUnits.lean) works on individual graph edges. It vanishes on lines, which [already have residual tests](Holant/PhaseLines.lean). Two strictly smaller positive dimensions have total weight below the parent's weight. Passing to the [sectors of a residual wire](Holant/PhaseWeight.lean) cannot increase total weight. The bound by the sum over $P$ also applies to [the signed library](Holant/UniformSigned.lean) with its own list. Starting with [the original type alone](Holant/StructuralClassification.lean) gives $h\leq w(d)$.

**Boolean corollary.** For any finite set of signatures on two states without the obstruction, [Holant.two_point_program](Holant/BooleanProgram.lean) gives at most five initial types and $h\leq1$. A split would retract a two-dimensional space from a product of two lines. Thus after the initial compression the program is either terminal or measures one two-dimensional type and then terminates. The one type can occur on many edges. This bound concerns the number of stages, and leaves the sums over assignments in place.

1. [Initial compression](Holant/UniformStart.lean) gives a zero certificate or a full input on the chosen list. A [split](Holant/UniformFork.lean) applies the prescribed fork at each full occurrence of its type and leaves the other occurrences unchanged.
2. A measurement round has one [aligned graph](Holant/JointTest.lean) for all choices of types and sectors. If the sector value is $Z$, the sum of the aligned values is $Z^m$ for a common positive copy count $m$. [One walk representation](Holant/UniformSupport.lean) computes the sums. The test allows cancellation between individual terms.
3. For each passing choice, the [opposite graph](Holant/JointPair.lean) uses a permutation preserving types and sectors inside [bounded batches](Holant/MixedPairing.lean). [The recorded child](Holant/JointChild.lean) is an actual legal division of the selected graph. One line carries the physical value and another records the copied label. [Preparing the old lines](Holant/LinePreparation.lean) keeps them available for later rounds. The contribution is the child's value divided by a [positive integer](Holant/JointAmount.lean).
4. All children execute the same remaining [program](Holant/UniformRuns.lean). [The terminal sectors](Holant/UniformTerminal.lean) are fixed per type, including carried lines. [At the minimum](Holant/UniformExpansion.lean) there is a zero vertex or a common formula for all consistent labels.

[Execution exists](Holant/UniformExecute.lean) even if some measured types are unused. The [common final menu and arity bound](Holant/UniformBounds.lean) are independent of the graph. The [edge count](Holant/UniformShape.lean) at each final graph is at most $2^h |E|$.

[Every intermediate graph](Holant/UniformResources.lean) also has bounded arity and at most a constant times $|E|$ edges. The constants are [functions of the program](Holant/UniformLimits.lean) and, for arity, the maximum input arity. This includes the [support graph and opposite graphs](Holant/UniformIntermediate.lean) before recording the labels.

Let $A$ be [the maximum dimension](Holant/UniformCapacity.lean) across the lists of ordinary types and carried lines in the program, with default $1$. Set $n=|E|$, $v=(2^h-1)n$ and $l=2^h n$. The [bounds for the fixed program](Holant/UniformEstimates.lean) are

| Quantity | Bound |
|---|---|
| Paths ending in a walk calculation | $A^v$ |
| Terms across all paths and consistent assignments | $A^{v+l}$ |
| Positive integer divisors | $a_p\le A^v$ and $a_p\mid (A!)^v$ |
| Total period of the directed walks at one leaf | $2l(A-1)$ |

Along each path at most $v$ edge occurrences can take part in measurement stages before a final graph with at most $l$ edges. [Each occurrence](Holant/UniformFactors.lean) permits at most $A$ sector choices and contributes at most one factor to the divisor. [The period bound](Holant/UniformCounts.lean) sums the logarithms of the sector dimensions at each end.

[Nonzero individual terms](Holant/UniformNonzero.lean) are exactly those with every active trace nonzero. A nonzero sum has such a term. Cancellation can make the sum zero even in the presence of such terms. Each [passing support test](Holant/UniformWitness.lean) has a specific assignment of copy labels with all active traces nonzero and with [invertible cut drawings](Holant/FixedCircuits.lean) at every occupied sector.

## Formula and bounds with repeated compression

Write $B=|E|(2^{d-1}-1)$ for the input edge set $E$. Each path $p$ of the calculation that reaches a walk leaf gives one family of consistent active assignments $A_p$. Its divisor $a_p$ is the product of the dimensions of the auxiliary circuits on that path. [Flattening the tree](Holant/GraphFlatten.lean) gives

$$
\operatorname{Hol}(F;G)=
\sum_{(p,t)\,\colon\, t\in A_p}
\frac{1}{a_p}
\prod_v c_{p,v}(t_v)
\prod_{C\text{ active at }t}
\operatorname{tr}\!\left(\prod_{i\in C}^{\longrightarrow}M_{p,i}(t)\right).
$$

The [summands](Holant/GraphTermCount.lean) use the actual [walk formula](Holant/GraphCircuits.lean) at a [leaf](Holant/GraphLeafSum.lean). A zero certificate contributes no summands. The theorem [**Instance.Tree.specification**](Holant/InstanceFormula.lean) gives four bounds.

| Quantity | Bound |
|---|---|
| Tree height including recompressions | $2B+1$ |
| Total number of pairs $(p,t)$ | $4^B$ |
| Positive integer divisors | $a_p\le 2^B$ and $a_p\mid(d!)^B$ |
| Sum of periods of all directed walks at any one leaf | $2B$ |

The [signed formula](Holant/SignedFormula.lean) uses $B=\sum_e(2^{d_e-1}-1)$, where $d_e$ is the dimension on edge $e$. Use the maximum type dimension in the factorial, with $1$ as the default on an empty list.

Each edge of dimension $r$ carries [weight](Holant/GraphBudget.lean) $2^{r-1}-1$. Recompression cannot increase the total. A split decreases it by at least one. Resolving a port spends [the weights of all selected edges](Holant/GraphCharges.lean) at once. There are at most $r^2$ choices of a sector and an opposite outcome per selected edge. [The divisor bound](Holant/GraphDivisors.lean) and [the count of terms](Holant/GraphGather.lean) follow by multiplying along paths and adding over outcomes. [The period bound](Holant/GraphPeriods.lean) counts the whole family of walks before a word assignment is chosen.

## From ordinary instances to full input edges

[**Holant.complex_inputs**](Holant/InitialProgram.lean) adds one choice of a finite list of encodings and a program for all the resulting wire types. Its depth bound is the weight of the list of encodings. The bound $w(|D|)$ applies to the program on just the original type.

[An ordinary instance](Holant/Instance.lean) chooses a member of the input set at every vertex, with the given order of its ports. Each edge occurs exactly twice. Its two signs are assigned inside the proof. Self-loops, parallel edges, nullary vertices and the empty graph are allowed. The value is the usual sum over edge colourings of the product of the vertex entries.

* [**Instance.compress**](Holant/InitialProgram.lean) applies even without assuming absence of the obstruction. The graph has value zero or there is a graph on the same incidences, using types from the finite list, with all cuts full and the same value.
* [**compress_graph**](Holant/InputCompression.lean) gives more information. A zero vertex in the common minimum certifies value zero. Otherwise the smaller tables come from a pair of diagram-cone maps on each edge. Every pair splits an idempotent and uses the same fixed enlarged menu.
* [The converse support test](Holant/ReturnCriterion.lean) lifts identity returns from a minimum by preservation of determinants. The [chosen support image](Holant/EdgeSupport.lean) can be oblique. Its trace determines the [common coordinate dimension](Holant/EdgeEncoding.lean). [The atlas](Holant/InputCharts.lean) of admissible coordinate spaces is chosen before the graph.
* The [projected minimum](Holant/InputSupport.lean) has [full cuts](Holant/InputFull.lean) and [the same value](Holant/InputValue.lean). [One rational change of coordinates](Holant/InputLimit.lean) proves it lies in the orbit closure of the smaller source. The product of its denominators is one at the chosen limit. This gives a simultaneous proof over $\mathbb C$ without a choice of flags.

## Repeated compression and the first graph transformations

[**Holant.complex_entry**](Holant/UniformEntry.lean) adds one uniform sequence of graph operations to the structural equivalences. The atlas, split sequence and first terminal or measurement are selected before the graph. They work for every ordinary instance of the same signature set.

* [**future_atlas**](Holant/FutureAtlas.lean) first chooses a common passage of the input menu. After this choice the finite list of port names covers every nonzero idempotent in the cone of every later compatible menu. The numerical converters may change. In dimension $d$ the list has at most $\sum_{r=1}^d \binom{d}{r}^2=\binom{2d}{d}-1$ entries. For a fixed rank $r$, two distinct chosen projections $T_iR_i$ and $T_jR_j$ obey $\det(R_iT_j)\det(R_jT_i)=0$. The [determinant expansion](Holant/ChartPacking.lean) reduces to [distinct minors](Holant/RankMinors.lean) since repeated columns vanish and reordering contributes only a sign. [The overlap matrix](Holant/RankPacking.lean) is the identity and factors through pairs of $r$-element column sets. [Transport](Holant/ChartPassage.lean) preserves this test. [Maximality](Holant/ChartMaximum.lean) and [a temporary extension](Holant/ChartFuture.lean) give the coverage.
* [**FutureAtlas.closed**](Holant/ClosedPorts.lean) also covers projections on ports already obtained from the atlas. [Extending by zero](Holant/NestedAtlas.lean) reduces them to projections on the original port. [**Diagram.SupportedOn.compress**](Holant/RepeatCompression.lean) applies this to all edges of a later graph. Outside the zero case each edge keeps its type or decreases strictly in dimension.
* [**Prefix.execute**](Holant/ProgramPrefix.lean) transports the vertex tensors through the common changes of coordinates and expands every split across the graph. Each step preserves the scalar and increases each vertex arity and the total edge count by at most a factor of two. [Exposure](Holant/ExposeReturns.lean), [independent changes on the strands](Holant/StrandOrbit.lean), and [erasing duplicated sector labels](Holant/SeparatedFull.lean) prove the full-return implication separately for each incidence. The [sum of the exposed words](Holant/StrandExpansion.lean) is the action of the [two physical converters](Holant/StrandConverters.lean).
* [**Instance.enter**](Holant/UniformEntry.lean) starts at the ordinary unsigned graph. After the initial compression and all consecutive splits, the graph has the original scalar. If this reaches a terminal or uses none of the measured types, [**Stop.unused**](Holant/ProgramEntry.lean) yields the [shared walk formula or a zero vertex](Holant/ProgramTerminal.lean).

## A fixed list for later graph operations

[**Holant.complex_setup**](Holant/EquippedInputs.lean) chooses a single menu and one code for the whole set of signatures, before the graph. Every port on the list has a residual test, a legal split to two smaller ports on the list, or both measurement devices. Both converters of **each individual outcome** of either measurement are available in that menu. All such outcomes have one-dimensional ports. The list is closed under the simultaneous compression theorem.

* [**complete_ports**](Holant/PortCompletion.lean) reserves a whole atlas for each child of a split and restores the parent at the end. [The budget](Holant/PortBudget.lean) has base $R=1+2\binom{2d}{d}$ in dimension $d$. Splitting an entry reduces the budget by at least one, even after adding both atlases. [**library**](Holant/PortLibrary.lean) bounds the initial list, including the restored parents, by $R^d\bigl(\binom{2d}{d}-1\bigr)$ entries.
* [**install_lines**](Holant/LineOutputs.lean) uses the image rule for an individual projector. [**Device.install**](Holant/DeviceOutputs.lean) applies it simultaneously to both measurements. [**Library.install**](Holant/LibraryActions.lean) appends only one-dimensional ports to the bounded list. The total list is finite. The displayed length bound concerns the list before this last addition.
* [**Input.dispatch**](Holant/GraphDispatch.lean) gives a walk formula, a simultaneous split, or an occupied measured port of dimension at least two with all outputs prepared. [The split](Holant/GraphForkStep.lean) acts at every occurrence of the chosen type and strictly decreases [the sum of $3^{\dim(e)}$ over the graph edges](Holant/GraphPotential.lean). Recompression can bring back earlier types, and never increases that sum.

## Both measurements on actual graphs

[The partial trace](Holant/BatchCut.lean) opens every occurrence of the chosen type and contracts all other edges. [The physical output rule](Holant/GraphOutputs.lean) inserts the actual product of the two named converters on each selected wire. To realize a new vertex, [matching signed coordinates](Holant/GraphSynthesis.lean) proves that a single legal reordering works on all boundary assignments.

* For the opposite measurement, [balanced batches](Holant/BatchArrangement.lean) allow dummy ends to be paired within a vertex. [The open tensor equality](Holant/BatchPairing.lean) and [the resolution at a sector tuple](Holant/BatchLayer.lean) give each sector scalar by division. [The step on the original graph](Holant/GraphMeasure.lean) keeps the number of edges unchanged. All unmeasured ports retain their names.
* For the aligned measurement, [the simultaneous site permutation](Holant/SitePacking.lean) groups the copies of each measured edge. [The other edges stay separate](Holant/SheetEntry.lean). [The copied network](Holant/SheetSupport.lean) is shared by all sectors and outcomes. Its edge count and each vertex arity grow by at most the number of copies.
* [The two graph identities](Holant/GraphBothBranches.lean) use the same device and sectors. [The support test](Holant/GraphSupportTest.lean) runs calculations from the same policy on all the aligned graphs. The **sum** of their values detects a nonzero sector and permits the opposite sum to be restricted to that support. Individual nonzero terms can cancel.
* [The terminating recursion](Holant/GraphRecursion.lean) needs only the opposite identity. It divides by a nonzero integer even on a vanishing sector. The extra support calculation has its own height bound and is not included in the size of the single-copy formula above.

### Fullness in the two measurements

[**Faces.full_on_support**](Holant/ChosenPhysical.lean) concerns a full input with one measured device on arbitrarily many edges, with residual data on the other edges. Fix an old sector on every edge, with value $Z$. The sector labels are local at their vertices. A loop has two separate incidences.

* [Grouping copies](Holant/TiedRetained.lean) leaves every retained cut full. The scheme in [TiedSites](Holant/TiedSites.lean) puts all copies of a measured slot on one wire. A cut at one retained strand with old return $M$ gives the new return $(\operatorname{tr} M)^{m-1}M$ up to reindexing. [Trace visibility](Holant/TraceVisibility.lean) recovers the identity.
* [Recombining the line projections](Holant/PowerIdentity.lean) recovers the grouped tensor at every vertex. The [refinement theorem](Holant/CoarseReturns.lean) allows oblique coordinates and passes through simultaneous orbit limits. Thus [aligned_full](Holant/PowerMeasured.lean) provides the ordinary cuts for applying the residual walk formula to all the support outcomes together.
* [The two closed sums](Holant/ChosenBranches.lean) give $Z^m$ on the support side and $Z$ times the product of circuit dimensions on the opposite side. If $Z\ne 0$, some support outcome has nonzero value.
* [An expansion of the open tensor](Holant/TwistPhysicalFormula.lean) uses one shift on each dummy circuit. It holds for arbitrary matrices on the different sheets. The [line factors](Holant/CarrierMixed.lean) give the prescribed entries for independently chosen ray labels at opposite ends. [The resulting polynomial](Holant/FaceExpansion.lean) respects the changes of coordinates at the retained slots. [The support implication](Holant/PhaseSurvival.lean) gives identity returns at every retained end in its selected sector of the exposed opposite graph.

These arguments take place over the complex numbers. No finite-characteristic version is used.

## The structural criterion

[Holant.structural_criterion](Holant/Criterion.lean) proves the equivalence for the six rules of derivation for any algebraically closed coefficient subfield containing the input entries. The quantifiers range over all finite derivations starting at the same set.

1. Every positive definite two-wire gate factors across its wires.
2. Every positive semidefinite two-wire gate has [block form](Holant/Blocks.lean), including singular gates and the zero gate.
3. Every joint occurrence of a three-group tensor and its reversed conjugate has the [three-pair form](Holant/Blocks.lean).

[The named-output version](Holant/NamedCriteria.lean) has a single gate or the two jointly produced tensors as its entire final list. Local testing of fresh names is sufficient in the constructions. [Renumbering a derivation](Holant/TagHistory.lean) gives one in which discarded tags never recur. This preserves [all six rules](Holant/RetagMove.lean), including [a simultaneous coordinate limit](Holant/RetagOrbit.lean), and leaves the entries of the final tensors unchanged.

[Rule 3](Holant/Rules.lean) also checks the underlying bundle for an empty product. [Holant.word_available](Holant/WordBundle.lean) proves that the extra premise is equivalent to each constituent type occurring in the current menu. Any nonempty string supplies that evidence already. The empty string has only scalar multiples of the identity in its closure, all drawable by wiring when their entries are in the chosen field. The [lift on an unexposed space](Holant/LiftWords.lean) always has an actual letter, including when the inner word is empty.

The proof includes the construction of the necessary new names. It assumes neither arbitrary unary signatures nor a free adjoint operation. The criterion still quantifies over all descendants. This equivalence alone supplies no decision algorithm.

| Step | Proof |
|---|---|
| Algebraic powers and the coefficient field | [Interpolation](Holant/Interpolation.lean), [spectral calculus](Holant/Spectral.lean), [descent](Holant/Scalars.lean) |
| Balanced transfer and its fixed space | [Normalization](Holant/Normalize.lean), [loss formula](Holant/Energy.lean), [paired algebra](Holant/Paired.lean), [projection](Holant/Projection.lean) |
| Two simultaneous representations | [Matrix units](Holant/SectorAtoms.lean), [frames](Holant/Frames.lean), [coordinates](Holant/Coordinates.lean), [top projection](Holant/Top.lean), [recovery](Holant/Recover.lean) |
| Expose sectors and remove all intermediate modes | [Exposure](Holant/Expose.lean), [agreement](Holant/Matched.lean), [square identity](Holant/Swap.lean), [diagonal](Holant/Diagonal.lean), [off diagonal](Holant/OffDiagonal.lean), [full support](Holant/Full.lean) |
| Recover singular gates and purifications | [Supports](Holant/Support.lean), [lifting](Holant/Lift.lean), [equivalences](Holant/Structure.lean) |

### Ranks and concrete tests

For a block gate $H$ write $S_x$ for the shared Schmidt space and $U_x,V_x$ for the two private spaces. [Both ranks](Holant/BlockRanks.lean) are exact, even if part of the ambient space is unused.

$$
 \operatorname{rank} H=\sum_x \dim U_x\dim V_x,\qquad
 \operatorname{rank} H_{\mathrm{flat}}=\sum_x(\dim S_x)^2.
$$

The second identity follows by [recovering both Schmidt indices](Holant/BlockLeg.lean) from each side of the flattening. [Two singular projectors](Holant/SingularBlocks.lean) show why positive definiteness is needed in the obstruction. The projector for the state $(3|00\rangle+4|11\rangle)/5$ has ranks $1$ and $4$. Projection onto the two matching classical labels has ranks $2$ and $2$. Both have block form. [The empty collection of sectors](Holant/Lift.lean) gives zero.

[The joint example](Holant/BooleanCheck.lean) uses two copies of ternary equality and one binary table $M$. The diagram has diagonal entries $M_{ij}$ and its flattening has rank exactly $\operatorname{rank} M$. When all entries are positive and that rank exceeds one, the proof gives the obstruction for **any set containing both signatures**. It specializes to the two-element set in [the manuscript](https://github.com/radomite/algebraic-complexity/blob/157af395e75a6b4ec5f5b9e81bec02abf8222704/holant/complex-holant.tex) with $M=\left(\begin{smallmatrix}1&1\\1&2\end{smallmatrix}\right)$.

## Balance over the signature field

[The representative theorem](Holant/Representative.lean) assumes that the algebraically closed coefficient field is stable under conjugation. A single legal coordinate step yields a balanced list. In this list the actual trace tests separate the operator span on **every** boundary. There is no need to specify a finite set of boundaries in advance.

| Step | Proof |
|---|---|
| Invariants are linear combinations of physical wirings | [Monomials](Holant/TypedPairs.lean), [density](Holant/UnitaryDensity.lean), [permutation span](Holant/Schur.lean), [signed tensors](Holant/InvariantWiring.lean) |
| The conjugate lies in the span | [Haar averaging](Holant/OrbitAverage.lean), [resolvents](Holant/Resolvent.lean), [peak estimate](Holant/PeakSeparation.lean), [signed balance](Holant/ReplicaBalance.lean), [span operations](Holant/SpanCalculus.lean) |
| Find a simultaneous minimum and separate operators | [Minimization](Holant/OrbitMinimum.lean), [marginal equations](Holant/Moments.lean), [separation](Holant/Separation.lean) |
| Descend all the equations to the coefficient field | [Approximation](Holant/Approximation.lean), [simple roots](Holant/NearbyRoots.lean), [field extension](Holant/ApproxLift.lean), [conjugation](Holant/StarSpecialize.lean), [orbit equations](Holant/OrbitField.lean), [balance equations](Holant/BalanceField.lean) |

## From linear spans to diagram cones

[Grouped sites](Holant/Sheets.lean) keep distinct wire types distinct. [Unpacking](Holant/Unpack.lean) gives one diagram repeated on every sheet, up to scale. [The homogeneous polynomial argument](Holant/Projective.lean) converts a statement about spans for every number of sheets into [adjoint stability of the cone](Holant/TypedReplica.lean). This step assumes that every grouped list is balanced.

[Tagged balance](Holant/TaggedBalance.lean) verifies that hypothesis for a list with at most one incidence of each sign per site. [Equivariant replay](Holant/Replay.lean) keeps track of all uses of each name, so [the tagged representative](Holant/Preservation.lean) preserves every closed evaluation and has stable cones. Balance on the original list alone has not been used to assert stability on arbitrary lists.

## Uniform structure for a whole list

[Adjoin](Holant/Adjoin.lean) keeps constructions compatible with later extensions. For an exposed family whose span contains the identity, [the family theorem](Holant/Semisimple.lean) constructs the trace projection and proves semisimplicity under a separation assumption on the physical tests. [Central sectors](Holant/Central.lean) and [the legal split](Holant/Split.lean) use that projection in the original representation. [Unfolding](Holant/Unfolding.lean) proves strict decrease for both new dimensions under the two nontriviality hypotheses. [The field argument](Holant/CodeField.lean) specializes the converters simultaneously. [BalancedList.split](Holant/Separation.lean) combines the results for an exposed family on a balanced list.

[Simultaneous first factors](Holant/MeasurementFirst.lean) and [their products](Holant/MeasurementProduct.lean) give the measurement construction given suitable exposed families and proof adjoints. See [the residual families](#residual-families) for the corresponding trace conditions.

## What can be inferred from a diagram cone

[Uniform powers](Holant/EigenField.lean), [finite-order interpolation](Holant/PowerJets.lean) and [bounded words](Holant/Units.lean) justify [realization of invertible cone gates](Holant/InvertibleCone.lean). [Fixed supports](Holant/FixedSupport.lean) and [oblique images](Holant/Oblique.lean) recover specified coordinate maps in enlarged cones. The given maps need not themselves be actual diagrams.

The [power curve](Holant/CyclicCurve.lean) and [two-loop invariant](Holant/Delta.lean) produce one exponent for the invertible gates of a fixed two-wire cone. [No mixing](Holant/Mixing.lean) and [exact conversions](Holant/MakeCopies.lean) turn cone membership of ternary copies in every orientation into actual pins and copies after extension. This part uses no free adjoints on other boundaries.

[Hidden variables](Holant/Hidden.lean), [linear elimination](Holant/Eliminate.lean) and [finite-order lifting](Holant/JetTransfer.lean) give a method of imposing equations before taking joint orbit closure. The [idempotent correction](Holant/ProjectJets.lean), [finite charts](Holant/Charts.lean) and [joint supported test](Holant/SupportedTest.lean) prove necessity of (H) on the exact cones. [Copy correction](Holant/CopyLift.lean) applies in a specified alphabet with the stated diagram substitutions. It uses no supplied unit.

The [frame lift](Holant/FrameLimit.lean) and [joint correction](Holant/PatternLimit.lean) retain a specified basis on a moving image. The [trace iteration](Holant/ConeIteration.lean) uses contractions. [Realizing an encoded alphabet](Holant/PatternAlphabet.lean) and [density over the coefficient field](Holant/FactorDensity.lean) allow the copy basis itself to have arbitrary complex entries. [Test (R)](Holant/ReversedTest.lean) then follows on [joint orbit closures](Holant/ReversedOrbit.lean), assuming only the stated [rank bound on actual labelled families](Holant/PhysicalControl.lean) in addition to the field and obstruction hypotheses. The test allows independent similarities per block, shared by both families.

## Matched families

[Restoration of the labels](Holant/OrbitLabels.lean) and [transport of the algebra](Holant/OrbitAlgebra.lean) preserve the trace pairings. [The first maximum](Holant/FirstOptimum.lean) and [the joint maximum](Holant/SecondOptimum.lean) give displayed, faithful spaces at one and two copies. [The trace bound](Holant/MarkedBound.lean) yields [test (R) on both levels](Holant/ResidualOptimum.lean) under the dimension bounds there. It holds in all later enlargements. [The three matched levels](Holant/ThreeLevels.lean) satisfy the tensor, permutation and trace laws. [The available unit](Holant/TraceUnit.lean) of their realignment projects onto [the algebra of matrix legs](Holant/LegAlgebra.lean). [The common sectors](Holant/CommonSectors.lean) yield [the one-wire alternative](Holant/WireAlternative.lean).

[A cumulative orbit limit](Holant/PassageLimit.lean) retains original names through all intermediate steps. [Restoring the optima](Holant/RetainOptima.lean) makes the [joint alternatives](Holant/JointOptima.lean) simultaneous. [Transporting the factorization](Holant/Factorization.lean) and [strict descent](Holant/Resolution.lean) yield **[Holant.resolve_signatures](Holant/FactorTree.lean)** for finite sets over a conjugation-stable algebraically closed coefficient field. Under the criterion, either all signatures are nullary or there is one legal list with a common orbit limit preserving closed evaluations. Every original site is then a retract of a product of measured and residual leaves, with common parameters for the measured leaves and both reversed tests for the residual leaves.

## Residual families

[Controls](Holant/ResidualControl.lean) give the trace and characteristic-polynomial identities under the indicated maximality bound. [Tested families](Holant/ResidualSectorWords.lean) specify the remaining local hypotheses. Under these tests [the pairing theorem](Holant/ResidualPairedFamily.lean) constructs frames common to a slot and its sector. The matrices in those frames depend only on the two endpoint sectors and reconstruct the entries up to one scalar per word. [Gluing](Holant/ResidualGluing.lean) treats the two entire frontiers. [Stabilization](Holant/ResidualRefinement.lean) applies to a path-labelled refinement satisfying the stated truncation and size laws.

[Transport along paths](Holant/ResidualWalks.lean) proves proportionality at equal lengths from local and terminal comparisons. [Integral frames](Holant/ResidualBoundaryReturn.lean) use the paired boundary returns, the specified valuation hypothesis and balance. [Cover orders](Holant/ResidualCoverOrders.lean) realize divisibility conditions for finitely many reduced nontrivial walks.

[Rectangular charts](Holant/TransferChart.lean) and [the sector code](Holant/SectorCode.lean) handle varying supports. [The same weighted family](Holant/CodeFamily.lean) yields [ordinary](Holant/TargetPair.lean), [doubled](Holant/TargetDouble.lean) and [crossed](Holant/TargetCross.lean) tests under the hypotheses of [slot control](Holant/TargetPair.lean).

[One displayed tensor](Holant/WordDisplay.lean) suffices for the family argument. The only rank assumption is on the sum within each sector. [All partitions](Holant/RowPartitions.lean) and [both orientations of a pair](Holant/WordSites.lean) lead to **[Display.paired](Holant/WordPairing.lean)**. This gives fixed frames and pair matrices simultaneously for all its nonzero words.

[Joint sampling](Holant/JointSamples.lean) and [physical interpretation](Holant/RealizeTags.lean) transfer the tests of [two gates](Holant/TagLimit.lean) and [five simultaneous observations](Holant/TagPresent.lean) from the physical list to a tagged limit. [TagLimit.slot](Holant/TagControls.lean) and [TagLimit.dual_slot](Holant/TagDual.lean) use the same physical bounds at the two ends of a residual wire.

## Closed graphs

[Graph families](Holant/GraphSource.lean) require one physical presentation of all the labelled entries of a vertex. The [common minimum](Holant/GraphMinimum.lean) first gives each edge sector its own coordinates and then assembles the sectors in physical slots. [Full cuts](Holant/FullCuts.lean) express identity as a linear combination of returns through a specified vertex. They imply [simultaneous pairing](Holant/FullPairing.lean) at the minimum.

[Invariance of each contraction](Holant/GraphValue.lean), [elimination of inadmissible choices](Holant/GraphChoices.lean) and [substitution of common pair tables](Holant/GraphFactors.lean) give **[Family.evaluation](Holant/GraphEvaluation.lean)**. The formula works with arbitrary weights on the labels, including couplings between vertices. It keeps one bilinear contraction per whole edge.

### Tied copies and fixed choices

**[Tied.full](Holant/TiedFull.lean)** proves that every cut stays full on each separate copy, even when the copies at each vertex must use the same local label. [Copying the drawing](Holant/TiedDrawing.lean) and [closing the other copies](Holant/TiedGrid.lean) replace $M$ by $(\operatorname{tr} M)^{m-1} M$. [Visibility.visible](Holant/TraceVisibility.lean) treats arbitrary multiplicative sets of complex matrices. If their span contains identity, any multiplicatively closed complex subspace containing all members with nonzero trace contains identity as well. This recovers the missing directions without dividing by a zero trace.

**[Family.walks_and_returns](Holant/FixedCircuits.lean)** gives a stronger statement at a residual leaf. At the common minimum, choose one nonzero word per vertex with matching edge sectors. [Normalizing each word](Holant/FixedBalance.lean) gives a balanced list because the normalized marginal depends only on the sector. [An invertible cut drawing](Holant/FixedInvertible.lean) exists on every occupied sector of the original list, using only the selected vertex tables. The assertion holds even if the scalar for that assignment vanishes by cancellation. A nonzero scalar implies these admissibility conditions.

### Periodic walks

The [path construction](Holant/PathSystem.lean) records transfer of matrix actions along a projected string of directed edges. [Branching](Holant/PathBranching.lean), [stabilization](Holant/PathStability.lean) and [two-sided intersections](Holant/GraphCross.lean) produce [the common factors](Holant/GraphAtoms.lean). [The shift](Holant/GraphShift.lean) transports each nontrivial factor to one at the next edge. [A consistent assignment](Holant/GraphAssignment.lean) activates an entire periodic walk or none of it.

The [common pair table](Holant/AtomTable.lean) depends on the slots, endpoint sectors and factor indices. [Reconstruction](Holant/AtomWord.lean) supplies a scalar for each word. [The edge contractions](Holant/AtomEdges.lean) reduce to [traces of matrix products](Holant/AtomTrace.lean). For every consistent active assignment $t$ the resulting formula in [**Family.circuits**](Holant/GraphCircuits.lean) is

$$
  Z(t)=\prod_v c_v(t_v)\prod_{C\text{ active at }t}
  \operatorname{tr}\!\left(\prod_{p\in C}^{\longrightarrow}M_p(t)\right).
$$

All other assignments contribute zero. A single minimum, list of walks and set of pair tables works simultaneously for every assignment, even when a weight couples different vertices. The sum of the periods of the directed walks is bounded by the sum of $\lfloor\log_2\dim V\rfloor$ over directed edge sectors.

[**Family.ordinary**](Holant/GraphCircuits.lean) drops all return assumptions for edges consisting entirely of lines. At a minimum, [balance of each sector separately](Holant/GraphBalance.lean) shows that the two ends of a wire see the same sectors. [Restricting to the sectors that occur](Holant/VisibleWords.lean) preserves every actual word. A [choice of auxiliary frames](Holant/VisibleFrames.lean) at unused lines keeps the path tests defined. Only one-dimensional matrix algebras can be affected, so the nontrivial factors and actual contractions are unchanged. A zero vertex at the minimum gives the identically zero function.

## The uniform program

[**Tower.compile**](Holant/PhaseProgram.lean) proves existence by induction on the sum of $w(\dim W)$ over the ordinary types. Each step records an orbit limit, preservation of closed evaluations, a reachable list, and the [transport of all prior line types](Holant/PhaseCarry.lean).

* A [split](Holant/PhaseSplit.lean) gives two smaller types, the named converters and a matched sector sum. Mismatched sectors have value zero.
* A [measurement](Holant/PhaseSchedule.lean) covers the entire current list. It uses a common code of length $m=16N$, with $N>0$. The support child is terminal. The value child has fewer ordinary types in the induction order. Both use the same coordinates on the retained sectors. The [line carriers](Holant/PhaseCarrier.lean) and [line registry](Holant/PhaseRegistry.lean) record the actual named projections and converters.
* At a [terminal list](Holant/PhaseLeaf.lean), every remaining type comes with the required residual tests. The supplied graph must have closed wiring, physical alphabets, one joint family per vertex and [identity returns](Holant/FullCuts.lean) on the ordinary sectors. Labels on a line wire may be absent.

For each choice of measured sectors let $Z$ be the trace of the restricted open tensor. Summing these $Z$ gives the original trace. The [two branch identities](Holant/PhaseRecovery.lean) read

$$
  \sum_x Y(x,x)=Z^m,\qquad
  Z=\frac{\sum_x X(x,x)}{\prod_C \dim W_C}.
$$

The first equality detects support. A nonzero $Z$ has a witness with $Y(x,x)\ne0$. The second recovers the value by division by a nonzero product of dummy circuit dimensions. [The batch bound](Holant/PhaseUniform.lean) follows from Dickson’s lemma and is uniform in the graph for a fixed schedule and bound on local signed excess.
