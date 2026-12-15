import Holant.SingletonHolant
import Holant.SingularBlocks
import Holant.BooleanCheck
import Holant.UniformNonzero
import Holant.FiniteDomain
import Holant.UniformSigned
import Holant.RecordLayer
import Holant.ChosenPhysical
import Holant.PowerMeasured
import Holant.PhaseLayers
import Holant.PhaseNonzero
import Holant.TwistPhysicalFormula
import Holant.OpenTransfer
import Holant.FixedCircuits
import Holant.TiedFull
import Holant.TraceVisibility
import Holant.MenuSets
import Holant.GraphSupportTest
import Holant.ComplexHolant
import Holant.GraphOutputs
import Holant.GraphDispatch
import Holant.PortLibrary
import Holant.UniformEntry
import Holant.InitialProgram
import Holant.StructuralClassification
import Holant.PhasePhysical
import Holant.GraphCircuits
import Holant.GraphAssignment
import Holant.PathFrame
import Holant.GraphEvaluation
import Holant.FullPairing
import Holant.GraphPairing
import Holant.PackedMoments
import Holant.TagDual
import Holant.WordPairing
import Holant.TargetCross
import Holant.TargetDouble
import Holant.ResidualOldLabels
import Holant.ResidualWireProducts
import Holant.ResidualChoices
import Holant.ResidualFlagMinimum
import Holant.CodeFamily
import Holant.FactorTree
import Holant.ResidualPresentedAlgebra
import Holant.ResidualPassage
import Holant.ResidualFlatOrbit
import Holant.LegAlgebra
import Holant.ResidualPairedNetwork
import Holant.ResidualHalfNames
import Holant.ResidualIntegralPairs
import Holant.ResidualTraceSpecialization
import Holant.ResidualOptimum
import Holant.ResidualScaleCovers
import Holant.ResidualAlgebraicValues
import Holant.ReversedTest
import Holant.ResidualBoundaryReturn
import Holant.ResidualCoverOrders
import Holant.PatternAlphabet
import Holant.ResidualWalks
import Holant.PatternLimit
import Holant.CopyLift
import Holant.ResidualRefinement
import Holant.ResidualWireRefinement
import Holant.ResidualStarFactor
import Holant.SupportedTest
import Holant.ResidualGluing
import Holant.ResidualCirculation
import Holant.ProjectJets
import Holant.ResidualPairedFamily
import Holant.MakeCopies
import Holant.ResidualSlotFamily
import Holant.DeltaTest
import Holant.ResidualPairBlock
import Holant.ResidualSectorTest
import Holant.Oblique
import Holant.ConeField
import Holant.MeasurementComplete
import Holant.InvertibleCone
import Holant.MeasurementTower
import Holant.MeasurementBilinearClosure
import Holant.Preservation
import Holant.MeasurementBases
import Holant.TypedReplica
import Holant.Representative
import Holant.MeasurementProduct
import Holant.OrbitMinimum
import Holant.MeasurementUniform
import Holant.PeakSeparation
import Holant.MeasurementBoth
import Holant.MeasurementSupported
import Holant.Split
import Holant.MeasurementCross
import Holant.Central
import Holant.MeasurementOneAssembly
import Holant.Semisimple
import Holant.MeasurementAssembly
import Holant.MeasurementControlled
import Holant.Criterion
import Holant.MeasurementPairs
import Holant.MeasurementProjective
import Holant.Diagonal
import Holant.MeasurementFixed
import Holant.MeasurementBlocks
import Holant.Top
import Holant.Partial
import Holant.ResidualOrbit
import Holant.MeasurementResolutions
import Holant.MeasurementUnitary
import Holant.Expose
import Holant.Recover
import Holant.Normalize
import Holant.Structure
import Holant.ResidualProducts
import Holant.ResidualRules

/-! Entry point for the formalization of unrestricted complex Holant. -/

#print axioms Holant.finite_witness
#print axioms Holant.BlockForm.factors
#print axioms Holant.triangle_iff_blocks
#print axioms Holant.power_limit
#print axioms Holant.PowerPoint.onSupport_pow
#print axioms Holant.Reach.sqrt
#print axioms Holant.blocks_iff_threeGroups
#print axioms Holant.structure_of_set
#print axioms Holant.Residual.charpoly_of_traceLaw
#print axioms Holant.Residual.controls_of_maximality
#print axioms Holant.Residual.test_from_maximality
#print axioms Holant.Residual.proportional_from_test
#print axioms Holant.Residual.ReversedTest.scalar
#print axioms Holant.Reach.hermitianSupport
#print axioms Holant.Reach.matrixInverse
#print axioms Holant.normalized_balanced
#print axioms Holant.undo_normalization
#print axioms Holant.Balanced.loss
#print axioms Holant.Balanced.normalize
#print axioms Holant.Balanced.projection
#print axioms Holant.Balanced.atoms
#print axioms Holant.Atom.scalar
#print axioms Holant.bridge_of_nonzero
#print axioms Holant.Bridge.weight
#print axioms Holant.Residual.unit_assignment_at_target
#print axioms Holant.Measurement.self_dual_code
#print axioms Holant.Measurement.commute_of_malcev
#print axioms Holant.OrthProj.nonempty_frame
#print axioms Holant.SectorAtoms.coordinates
#print axioms Holant.Coordinates.limit
#print axioms Holant.Coordinates.recovery
#print axioms Holant.blockForm_of_idempotent
#print axioms Holant.Extends.normalization
#print axioms Holant.Coordinates.expose
#print axioms Holant.Measurement.uniform_measurement
#print axioms Holant.Measurement.hs_paired
#print axioms Holant.Coordinates.expose_agreement
#print axioms Holant.Extends.labels
#print axioms Holant.NoQ.testSquare
#print axioms Holant.square_lifted
#print axioms Holant.Coordinates.local_eq
#print axioms Holant.Coordinates.diagonal_fixed
#print axioms Holant.Measurement.Corner.unchanged_scalar
#print axioms Holant.Labels.overlap
#print axioms Holant.Coordinates.off_zero
#print axioms Holant.Balanced.idempotent
#print axioms Holant.NoQ.full
#print axioms Holant.NoQ.positive
#print axioms Holant.NoQ.positiveBlocks
#print axioms Holant.noQ_iff_blocks
#print axioms Holant.noQ_iff_threeGroups
#print axioms Holant.structural_criterion
#print axioms Holant.Measurement.ScaledFrame.inverse
#print axioms Holant.Measurement.WordTests.projective_order
#print axioms Holant.Measurement.WordTests.finite
#print axioms Holant.Measurement.WordTests.size_bound
#print axioms Holant.Measurement.WordTests.raySystem
#print axioms Holant.Measurement.WordTests.exhausted
#print axioms Holant.Adjoin.finite
#print axioms Holant.Adjoin.conjugate
#print axioms Holant.Admits.inner_inverse
#print axioms Holant.Triangle.regular
#print axioms Holant.Tester.radical_test
#print axioms Holant.TraceProjection.of_gram
#print axioms Holant.power_spans
#print axioms Holant.TraceFaithful.blocks
#print axioms Holant.Measurement.Exposed.semisimple
#print axioms Holant.Measurement.Exposed.word_tests
#print axioms Holant.Measurement.Exposed.gram_test
#print axioms Holant.Measurement.two_copy_basis
#print axioms Holant.Measurement.Exposed.support_inverse
#print axioms Holant.MatrixSystem.controls
#print axioms Holant.Measurement.Exposed.central
#print axioms Holant.Measurement.one_copy_basis
#print axioms Holant.Specialization.exists_pt
#print axioms Holant.Unfold.Code.descend
#print axioms Holant.MatrixSystem.exchange_admits
#print axioms Holant.split_idempotent
#print axioms Holant.MatrixSystem.code_exchange
#print axioms Holant.MatrixSystem.smaller
#print axioms Holant.MatrixSystem.split
#print axioms Holant.Measurement.Exposed.split
#print axioms Holant.Measurement.RaySystem.abelian
#print axioms Holant.Measurement.RaySystem.bicharacter
#print axioms Holant.Replica.unitary_density
#print axioms Holant.Replica.Intertwines.wiring
#print axioms Holant.Replica.Fixed.diagram
#print axioms Holant.Replica.Motion.fixed
#print axioms Holant.Replica.Weight.coefficient
#print axioms Holant.Replica.NullMoments.peak
#print axioms Holant.Replica.Aligned.detect
#print axioms Holant.Measurement.RaySystem.both
#print axioms Holant.Measurement.PartialResolution.name
#print axioms Holant.Measurement.PartialResolution.transfer
#print axioms Holant.Replica.Narrow.named
#print axioms Holant.Replica.BalancedList.narrow
#print axioms Holant.Replica.BalancedList.star
#print axioms Holant.Replica.BalancedList.separates
#print axioms Holant.Replica.BalancedList.split
#print axioms Holant.Replica.Minimum.balance
#print axioms Holant.Replica.numerical_minimum
#print axioms Holant.Replica.complex_minimum
#print axioms Holant.Measurement.uniform_joint
#print axioms Holant.star_specialize
#print axioms Holant.Replica.orbit_specialize
#print axioms Holant.Replica.balanced_iff
#print axioms Holant.Replica.balanced_representative
#print axioms Holant.Replica.reach_separating
#print axioms Holant.Measurement.Corners.first_basis
#print axioms Holant.Measurement.Corners.both_factors
#print axioms Holant.Measurement.measure_paired_list
#print axioms Holant.Replica.unpack
#print axioms Holant.Replica.cone_iff
#print axioms Holant.Replica.InCone.join
#print axioms Holant.Replica.typed_replica
#print axioms Holant.Replica.Tagged.all
#print axioms Holant.Replica.Tagged.representative
#print axioms Holant.Change.trace
#print axioms Holant.Replica.replay
#print axioms Holant.Replica.Replay.trace
#print axioms Holant.Replica.preserve_closed
#print axioms Holant.Replica.Tagged.covers
#print axioms Holant.Measurement.measure_factor_list
#print axioms Holant.Words.cyclic_prime
#print axioms Holant.Words.PrimeSet.power_test
#print axioms Holant.Words.words
#print axioms Holant.Words.finite_generators
#print axioms Holant.Words.uniform_bases
#print axioms Holant.Words.drawn_uniform
#print axioms Holant.Replica.ConeMap.admits
#print axioms Holant.Measurement.Exposed.uniform_adjoint
#print axioms Holant.Measurement.measure_two_levels
#print axioms Holant.Measurement.traceLetter_rank_one
#print axioms Holant.Measurement.central_lines_system
#print axioms Holant.Measurement.TraceClosure.basis
#print axioms Holant.Words.lift_cone
#print axioms Holant.Words.fixed
#print axioms Holant.Replica.ConeMap.sandwich
#print axioms Holant.Replica.ConeMap.oblique
#print axioms Holant.NoQ.cone_pd
#print axioms Holant.Measurement.measure_exposed_pairs
#print axioms Holant.Words.has_logs
#print axioms Holant.Words.polarize
#print axioms Holant.NoQ.product_power
#print axioms Holant.Replica.loop_min
#print axioms Holant.NoQ.uniform_delta
#print axioms Holant.Interaction.test
#print axioms Holant.Residual.TestedPair.compare
#print axioms Holant.Residual.single_doubled_sector
#print axioms Holant.Replica.InCone.classical
#print axioms Holant.Replica.ThroughEquality.both
#print axioms Holant.Replica.CopyCone.test
#print axioms Holant.Replica.links_iff
#print axioms Holant.Replica.CopyCone.alphabet
#print axioms Holant.Residual.FamilyTests.decomposition
#print axioms Holant.Words.IdemLift.correct
#print axioms Holant.Jets.certificate
#print axioms Holant.Jets.eliminate
#print axioms Holant.Jets.transfer
#print axioms Holant.Jets.project
#print axioms Holant.Residual.SectorWords.Tests.paired_family
#print axioms Holant.Residual.SectorWords.FixedPairs.reconstruct
#print axioms Holant.Replica.finite_charts
#print axioms Holant.Replica.Chart.encode
#print axioms Holant.Interaction.delta_retract
#print axioms Holant.NoQ.uniform_supported
#print axioms Holant.JointLimit.projected
#print axioms Holant.NoQ.supported_test
#print axioms Holant.NoQ.supported_product
#print axioms Holant.Residual.ColumnFull.glue
#print axioms Holant.Residual.closed_of_sector_balance
#print axioms Holant.Jets.Multiplication.exact_copy
#print axioms Holant.Jets.Multiplication.interpolation
#print axioms Holant.Jets.Multiplication.lift
#print axioms Holant.Residual.HalfTrees.stabilize
#print axioms Holant.Residual.HalfTrees.unique_continuation
#print axioms Holant.Residual.Factor.Closed.realize
#print axioms Holant.Residual.Join.refine
#print axioms Holant.Jets.frame_limit
#print axioms Holant.Jets.Pattern.Laws.lift
#print axioms Holant.Jets.Pattern.sequence_change
#print axioms Holant.Jets.Pattern.diagram_laws
#print axioms Holant.Replica.encoded_alphabet
#print axioms Holant.Residual.Chain.System.equal_length
#print axioms Holant.closure_of_specializations
#print axioms Holant.Replica.encoded_dense
#print axioms Holant.Reversed.Bound.reversed
#print axioms Holant.Reversed.Bound.controls
#print axioms Holant.Reversed.Bound.proportional
#print axioms Holant.Residual.Coherent.integral_transport
#print axioms Holant.Residual.Chain.System.integral_of_balance
#print axioms Holant.Residual.UniformValue.factor
#print axioms Holant.Residual.Chain.System.integral_of_returns
#print axioms Holant.Residual.Cover.Directions.orders_in_covers
#print axioms Holant.Replica.restore_later
#print axioms Holant.Replica.reduce_family
#print axioms Holant.Replica.reduce_algebra
#print axioms Holant.Replica.largest_displayed
#print axioms Holant.Replica.maximum
#print axioms Holant.Replica.first_optimum
#print axioms Holant.Tower.Layer.balanced_sound
#print axioms Holant.Tower.Transfer.rank_eq
#print axioms Holant.Tower.Axis.reduce
#print axioms Holant.Tower.two_optima
#print axioms Holant.Tower.RankLimit.bound
#print axioms Holant.Tower.OptimalPair.tests
#print axioms Holant.Tower.optimum_or_reversed
#print axioms Holant.Residual.Scaling.Words.integral_scalars
#print axioms Holant.Residual.Scaling.algebraic_scaling
#print axioms Holant.Tower.LocalPair.levels
#print axioms Holant.Tower.ThreeLevels.measured
#print axioms Holant.Tower.Family.unit
#print axioms Holant.Tower.LegUnit.third
#print axioms Holant.Tower.LegUnit.product
#print axioms Holant.Tower.ThreeLevels.legs
#print axioms Holant.Residual.Scaling.Words.integral_of_networks
#print axioms Holant.Residual.Halves.assignment
#print axioms Holant.Residual.Catalogue.integral
#print axioms Holant.Residual.Detector.specialize
#print axioms Holant.Replica.Optimum.commuting
#print axioms Holant.Tower.Legs.common
#print axioms Holant.Tower.Legs.scalar_bounds
#print axioms Holant.Tower.Legs.exchange
#print axioms Holant.Tower.wire_alternative
#print axioms Holant.Replica.Passage.limit
#print axioms Holant.Tower.OptimalPair.restore
#print axioms Holant.Tower.joint_optima
#print axioms Holant.Tower.split_or_finish
#print axioms Holant.Tower.Factorization.later
#print axioms Holant.Tower.resolve_list
#print axioms Holant.Tower.Resolved.flatten
#print axioms Holant.resolve_signatures
#print axioms Holant.Residual.Detector.Realization.lap_trace
#print axioms Holant.Residual.Detector.Passage.projective
#print axioms Holant.Residual.Detector.Passage.trace
#print axioms Holant.Residual.Detector.Flat.equal

#print axioms Holant.TransferChart.agreement_cone
#print axioms Holant.Replica.SectorColumns.encoded
#print axioms Holant.Replica.SectorColumns.weighted
#print axioms Holant.Replica.Coded.adjoint
#print axioms Holant.Residual.Chain.System.AlgebraicFrames.Table.specialize_any
#print axioms Holant.Residual.Flags.Conditions.zero

#print axioms Holant.NoQ.square_test
#print axioms Holant.Tower.AllReversed.controls
#print axioms Holant.TransferChart.single
#print axioms Holant.SingleBlock.restrict
#print axioms Holant.MarginalRead.unique
#print axioms Holant.Replica.SliceMap.single
#print axioms Holant.PairFamily.single
#print axioms Holant.PairFamily.doubled
#print axioms Holant.PairFamily.crossed

#print axioms Holant.Residual.SectorWords.Display.tests
#print axioms Holant.Residual.SectorWords.Display.paired

#print axioms Holant.Replica.TagLimit.encoded
#print axioms Holant.Replica.TagLimit.slot
#print axioms Holant.Replica.TagLimit.dual_slot

#print axioms Holant.Layout.Packing.local_eq

#print axioms Holant.Layout.sector_data
#print axioms Holant.Layout.Vertex.Source.minimum
#print axioms Holant.Layout.Network.Family.minimum
#print axioms Holant.Layout.Network.Minimum.tests
#print axioms Holant.Layout.Network.Family.pairing

#print axioms Holant.Layout.Network.FullCuts.transport
#print axioms Holant.Layout.Network.Family.full_pairing

#print axioms Holant.Layout.Network.Family.evaluation

#print axioms Holant.Layout.Path.System.branching
#print axioms Holant.Layout.Path.System.coordinates
#print axioms Holant.Layout.Path.System.stable
#print axioms Holant.Layout.Path.System.fixed_part

#print axioms Holant.Layout.Network.Analysis.recurrence
#print axioms Holant.Layout.Network.Analysis.refine_both
#print axioms Holant.Layout.Network.Analysis.atom_frame
#print axioms Holant.Layout.Network.Analysis.Pass.advance
#print axioms Holant.Layout.Network.Analysis.assignment
#print axioms Holant.Layout.Network.Analysis.period_budget

#print axioms Holant.Layout.Network.Analysis.word_formula
#print axioms Holant.Layout.Network.Analysis.circuit_period
#print axioms Holant.Layout.Network.Analysis.trace_formula
#print axioms Holant.Layout.Network.Family.circuits
#print axioms Holant.Layout.Network.Minimum.opposite
#print axioms Holant.Layout.Network.Family.ordinary

#print axioms Holant.plan_signatures
#print axioms Holant.Measurement.Measured.device
#print axioms Holant.Measurement.Device.left_lines
#print axioms Holant.Measurement.Device.right_lines
#print axioms Holant.Measurement.Device.first_power
#print axioms Holant.Measurement.Device.choice

#print axioms Holant.Measurement.Batch.uniform
#print axioms Holant.Tower.Fork.split_sum
#print axioms Holant.Tower.Schedule.sum_Z
#print axioms Holant.Tower.Schedule.two_branches
#print axioms Holant.Tower.Carrier.through
#print axioms Holant.Tower.AvailableLines.transport
#print axioms Holant.Tower.Terminal.evaluate
#print axioms Holant.Tower.compile
#print axioms Holant.structural_classification
#print axioms Holant.complex_signatures
#print axioms Holant.algebraic_signatures

#print axioms Holant.Layout.Network.Minimum.full_iff
#print axioms Holant.Tower.input_charts
#print axioms Holant.Layout.Compression.push_limit
#print axioms Holant.Layout.Compression.compress_graph
#print axioms Holant.Instance.compress
#print axioms Holant.initial_program
#print axioms Holant.complex_inputs

#print axioms Holant.Layout.Compression.Available.passage
#print axioms Holant.Layout.Network.LabelsFor.restore
#print axioms Holant.Layout.Compression.Available.walks
#print axioms Holant.Layout.Network.Separated.full_iff
#print axioms Holant.Layout.Strand.expand_value
#print axioms Holant.Layout.Strand.expand_available
#print axioms Holant.Layout.Strand.expand_full
#print axioms Holant.Layout.Strand.expand_return
#print axioms Holant.Tower.Diagram.Input.split
#print axioms Holant.Tower.Diagram.Input.terminal
#print axioms Holant.Tower.Program.prefix
#print axioms Holant.Tower.Prefix.execute
#print axioms Holant.Tower.Overlap.size
#print axioms Holant.Tower.Retraction.Maximal.further
#print axioms Holant.Tower.future_atlas
#print axioms Holant.Tower.FutureAtlas.descend
#print axioms Holant.Tower.FutureAtlas.closed
#print axioms Holant.Tower.Diagram.SupportedOn.compress
#print axioms Holant.Instance.enter
#print axioms Holant.uniform_entry
#print axioms Holant.complex_entry

#print axioms Holant.Tower.split_budget
#print axioms Holant.Tower.complete_ports
#print axioms Holant.Tower.library
#print axioms Holant.Instance.start
#print axioms Holant.complex_library

#print axioms Holant.Tower.install_lines
#print axioms Holant.Measurement.Device.install
#print axioms Holant.Tower.Library.install
#print axioms Holant.complex_setup
#print axioms Holant.Tower.Diagram.Input.fork
#print axioms Holant.Tower.Diagram.Input.dispatch
#print axioms Holant.Tower.Diagram.SupportedOn.restart

#print axioms Holant.Layout.Compression.cut_trace
#print axioms Holant.Layout.Compression.cut_push
#print axioms Holant.Tower.Diagram.resolve_graph
#print axioms Holant.Tower.Diagram.partial_output

#print axioms Holant.Layout.Compression.Fusion.batch_cut
#print axioms Holant.Layout.Compression.Fusion.Layer.sum
#print axioms Holant.Tower.Diagram.MeasuredStep.total
#print axioms Holant.Tower.Diagram.MeasuredStep.decrease
#print axioms Holant.Tower.Diagram.WalkSum.correct
#print axioms Holant.Tower.Operations.policy
#print axioms Holant.Tower.Diagram.Calculation.correct
#print axioms Holant.Tower.Diagram.Calculation.bound
#print axioms Holant.Tower.Diagram.calculate
#print axioms Holant.Instance.Tree.correct
#print axioms Holant.Instance.Tree.bound
#print axioms Holant.Tower.Diagram.MeasuredStep.outcomes
#print axioms Holant.Tower.Diagram.MeasuredStep.denominator
#print axioms Holant.Tower.Diagram.WalkSum.count
#print axioms Holant.Tower.Diagram.WalkSum.periods_le
#print axioms Holant.Tower.Diagram.Calculation.value_expand
#print axioms Holant.Tower.Diagram.Calculation.bound_expand
#print axioms Holant.Tower.Diagram.Calculation.tight
#print axioms Holant.Instance.Tree.formula
#print axioms Holant.Instance.Tree.specification
#print axioms Holant.recursive_classification
#print axioms Holant.complex_holant
#print axioms Holant.algebraic_holant

#print axioms Holant.Layout.Compression.Sheets.Grouping.cut_copies
#print axioms Holant.Tower.Diagram.MeasuredStep.both_branches
#print axioms Holant.Tower.Diagram.MeasuredStep.active
#print axioms Holant.Tower.Diagram.MeasuredStep.tests
#print axioms Holant.Tower.Diagram.MeasuredStep.keep_iff
#print axioms Holant.Tower.Diagram.MeasuredStep.value_on_support

#print axioms Holant.SignedInstance.Tree.specification
#print axioms Holant.signed_classification
#print axioms Holant.signed_holant
#print axioms Holant.algebraic_signed_holant
#print axioms Holant.Menu.criterion_set
#print axioms Holant.Signature.coefficients_initial

#print axioms Holant.Visibility.visible
#print axioms Holant.Visibility.tied

#print axioms Holant.Layout.Tied.cut
#print axioms Holant.Layout.Tied.returns
#print axioms Holant.Layout.Tied.full

#print axioms Holant.Layout.Network.Frozen.balanced
#print axioms Holant.Layout.Network.Frozen.invertible
#print axioms Holant.Layout.Network.Family.walks_and_returns
#print axioms Holant.Layout.Network.Family.nonzero_returns

#print axioms Holant.Layout.Network.Frozen.merged_unit
#print axioms Holant.Layout.Network.Frozen.transfer
#print axioms Holant.Measurement.Device.simultaneous
#print axioms Holant.Measurement.Device.parallel_same
#print axioms Holant.Measurement.Device.independent_same

#print axioms Holant.Layout.Network.Faces.opposite_full
#print axioms Holant.Layout.Network.Faces.opposite_nonzero

#print axioms Holant.Layout.Network.Faces.layers_nonzero
#print axioms Holant.Layout.Network.Faces.physical_nonzero

#print axioms Holant.Layout.Tied.Grouped.full
#print axioms Holant.Layout.Network.Refinement.returns
#print axioms Holant.Layout.Network.Faces.stack_identity
#print axioms Holant.Layout.Network.Faces.grouped_cuts
#print axioms Holant.Layout.Network.Faces.aligned_full
#print axioms Holant.Layout.Network.Faces.measured_full

#print axioms Holant.Layout.Network.Faces.support_power
#print axioms Holant.Layout.Network.Faces.opposite_division
#print axioms Holant.Layout.Network.Faces.full_on_support

#print axioms Holant.Layout.Network.Refinement.split_return
#print axioms Holant.Layout.Strand.record_exists
#print axioms Holant.Layout.Network.Faces.narrow_value
#print axioms Holant.Layout.Network.Faces.narrow_full
#print axioms Holant.Layout.Network.Faces.recorded_child
#print axioms Holant.Layout.Network.Faces.physical_child

#print axioms Holant.Layout.Network.Faces.Pairs.Plan.build
#print axioms Holant.Layout.Network.Faces.power_table
#print axioms Holant.Layout.Network.Faces.Round.value
#print axioms Holant.Tower.Schedule.Placement.step
#print axioms Holant.Tower.UniformProgram.compile
#print axioms Holant.Tower.UniformProgram.execute
#print axioms Holant.Tower.UniformProgram.Runs.correct
#print axioms Holant.Tower.UniformProgram.Runs.formula
#print axioms Holant.Tower.UniformProgram.Runs.shape
#print axioms Holant.Tower.UniformProgram.Computes.correct
#print axioms Holant.Tower.UniformProgram.Computes.shape
#print axioms Holant.Instance.uniform
#print axioms Holant.SignedInstance.uniform
#print axioms Holant.uniform_holant
#print axioms Holant.signed_uniform_holant

#print axioms Holant.Layout.Network.Faces.Recording.scalar
#print axioms Holant.Tower.Fork.divide
#print axioms Holant.Tower.Terminal.selected
#print axioms Holant.Tower.Diagram.Expansion.finish

#print axioms Holant.Layout.Network.TraceReader.exact_entry
#print axioms Holant.Layout.Network.Faces.PowerTable.traceTest_power
#print axioms Holant.Layout.Network.Faces.PowerTable.traceTest_passes
#print axioms Holant.Layout.Network.Faces.Round.trace_value
#print axioms Holant.Tower.Schedule.Placement.trace_scalar
#print axioms Holant.Tower.UniformProgram.Runs.cost
#print axioms Holant.Tower.UniformProgram.Computes.estimates

#print axioms Holant.gate_rank
#print axioms Holant.rank_obstruction
#print axioms Holant.final_criteria
#print axioms Holant.Menu.final_criteria_set
#print axioms Holant.Signature.coefficients_algebraic
#print axioms Holant.Menu.coefficients_algebraic
#print axioms Holant.finite_domain_holant
#print axioms Holant.signed_finite_domain_holant
#print axioms Holant.algebraic_finite_domain_holant
#print axioms Holant.algebraic_signed_finite_domain_holant

#print axioms Holant.Move.retag
#print axioms Holant.Reach.freshen
#print axioms Holant.Reach.gate
#print axioms Holant.Layout.Network.TraceReader.accepts_iff
#print axioms Holant.Layout.Network.Faces.PowerTable.witness
#print axioms Holant.Tower.Diagram.Expansion.surviving_iff
#print axioms Holant.Tower.UniformProgram.Computes.witness

#print axioms Holant.Tower.Schedule.Placement.inspect
#print axioms Holant.Tower.UniformProgram.Runs.bounded

#print axioms Holant.Tower.Overlap.minor_factor
#print axioms Holant.Tower.Retraction.Apart.bound
#print axioms Holant.Tower.allowance_succ
#print axioms Holant.Tower.chart_cost
#print axioms Holant.Tower.Diagram.units_sum
#print axioms Holant.Tower.Fork.large
#print axioms Holant.Tower.UniformProgram.one_stage
#print axioms Holant.two_point_program
#print axioms Holant.Examples.joint_gate
#print axioms Holant.Examples.coupled_rank
#print axioms Holant.Examples.detected
#print axioms Holant.Examples.table_rank
#print axioms Holant.Examples.excludes_both
#print axioms Holant.Examples.pair_witness

#print axioms Holant.BlockLeg.left
#print axioms Holant.PairData.ordinary_rank
#print axioms Holant.PairData.flattening
#print axioms Holant.PairData.flattening_rank
#print axioms Holant.PairData.nonproduct_iff
#print axioms Holant.Examples.entangled_projector
#print axioms Holant.Examples.classical_projector

#print axioms Holant.word_available
#print axioms Holant.Move.one_state
#print axioms Holant.Reach.one_state
#print axioms Holant.Menu.OneState.no_rank_obstruction
#print axioms Holant.scalar_signatures
#print axioms Holant.one_state_program
#print axioms Holant.Instance.one_state_value

#print axioms Holant.empty_word_scalar
#print axioms Holant.empty_word_draw

/- Check every imported Holant declaration, including auxiliary theorems.
   This uses the same transitive dependencies as #print axioms. -/
open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut proofs : Nat := 0
  let mut used : NameSet := {}
  for name in env.header.moduleNames, mod in env.header.moduleData do
    if !(`Holant).isPrefixOf name then continue
    modules := modules + 1
    for ci in mod.constants do
      declarations := declarations + 1
      if let .thmInfo _ := ci then proofs := proofs + 1
      for ax in ← collectAxioms ci.name do
        if !#[`propext, `Classical.choice, `Quot.sound].contains ax then
          throwError "Unexpected axiom {ax} used by {ci.name} in {name}"
        used := used.insert ax
  if proofs == 0 then throwError "No imported Holant proofs found"
  logInfo m!"Holant audit checked {modules} modules, {declarations} declarations, {proofs} theorem declarations including auxiliary lemmas. Axioms {used.toList}"
