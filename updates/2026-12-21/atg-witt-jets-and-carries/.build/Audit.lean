import Local
import Measures
import Bound0
import Bound1
import Bound2
import Bound3
import Bound4
import Branches
import Coupled
import Jets
import JetFilter
import Legality
import DoublePole
import Carry
import Moments
import Pade
import WaveJet
import Discrepancy
import TransJet
import Wander
import Metric
import NewLocal
import AllWords
import Candidates
import Reduction

/-! # Kernel dependency audit -/
set_option pp.proofs false
#check @OddGreedy.PowerTest.Returns.modulus
#print axioms OddGreedy.PowerTest.Returns.modulus
#check @OddGreedy.PowerTest.Returns.mass
#print axioms OddGreedy.PowerTest.Returns.mass
#check @OddGreedy.PowerTest.Returns.weight
#print axioms OddGreedy.PowerTest.Returns.weight
#check @OddGreedy.PowerTest.Returns.cost
#print axioms OddGreedy.PowerTest.Returns.cost
#check @OddGreedy.PowerTest.Returns.total
#print axioms OddGreedy.PowerTest.Returns.total
#check @OddGreedy.PowerTest.Returns.tables
#print axioms OddGreedy.PowerTest.Returns.tables
#check @OddGreedy.PowerTest.Returns.letter_dvd
#print axioms OddGreedy.PowerTest.Returns.letter_dvd
#check @OddGreedy.PowerTest.Returns.initial
#print axioms OddGreedy.PowerTest.Returns.initial
#check @OddGreedy.PowerTest.Returns.pathLaw
#print axioms OddGreedy.PowerTest.Returns.pathLaw
#check @OddGreedy.PowerTest.Returns.pathDivides
#print axioms OddGreedy.PowerTest.Returns.pathDivides
#check @OddGreedy.PowerTest.Returns.pathLocal
#print axioms OddGreedy.PowerTest.Returns.pathLocal
#check @OddGreedy.PowerTest.Returns.pathUnit
#print axioms OddGreedy.PowerTest.Returns.pathUnit
#check @OddGreedy.PowerTest.Returns.law
#print axioms OddGreedy.PowerTest.Returns.law
#check @OddGreedy.PowerTest.Returns.divides
#print axioms OddGreedy.PowerTest.Returns.divides
#check @OddGreedy.PowerTest.Returns.unit
#print axioms OddGreedy.PowerTest.Returns.unit
#check @OddGreedy.PowerTest.Returns.strict
#print axioms OddGreedy.PowerTest.Returns.strict
#check @OddGreedy.PowerTest.Returns.increasing
#print axioms OddGreedy.PowerTest.Returns.increasing
#check @OddGreedy.PowerTest.Returns.margin
#print axioms OddGreedy.PowerTest.Returns.margin
#check @OddGreedy.PowerTest.Returns.total_add
#print axioms OddGreedy.PowerTest.Returns.total_add
#check @OddGreedy.PowerTest.Returns.sum_mass
#print axioms OddGreedy.PowerTest.Returns.sum_mass
#check @OddGreedy.PowerTest.Returns.telescope
#print axioms OddGreedy.PowerTest.Returns.telescope
#check @OddGreedy.PowerTest.Returns.expansion
#print axioms OddGreedy.PowerTest.Returns.expansion
#check @OddGreedy.PowerTest.Returns.turns
#print axioms OddGreedy.PowerTest.Returns.turns
#check @OddGreedy.PowerTest.Returns.square_dvd
#print axioms OddGreedy.PowerTest.Returns.square_dvd
#check @OddGreedy.PowerTest.Returns.precision
#print axioms OddGreedy.PowerTest.Returns.precision
#check @OddGreedy.PowerTest.Returns.inverse
#print axioms OddGreedy.PowerTest.Returns.inverse
#check @OddGreedy.PowerTest.Returns.probe
#print axioms OddGreedy.PowerTest.Returns.probe
#check @OddGreedy.PowerTest.Returns.pathProbe
#print axioms OddGreedy.PowerTest.Returns.pathProbe
#check @OddGreedy.PowerTest.Returns.probe_ok
#print axioms OddGreedy.PowerTest.Returns.probe_ok
#check @OddGreedy.PowerTest.Returns.liftCheck
#print axioms OddGreedy.PowerTest.Returns.liftCheck
#check @OddGreedy.PowerTest.Returns.lift_ok
#print axioms OddGreedy.PowerTest.Returns.lift_ok
#check @OddGreedy.PowerTest.Returns.regularPrimes
#print axioms OddGreedy.PowerTest.Returns.regularPrimes
#check @OddGreedy.PowerTest.Returns.base
#print axioms OddGreedy.PowerTest.Returns.base
#check @OddGreedy.PowerTest.Returns.leading
#print axioms OddGreedy.PowerTest.Returns.leading
#check @OddGreedy.PowerTest.Returns.active
#print axioms OddGreedy.PowerTest.Returns.active
#check @OddGreedy.PowerTest.Returns.gain
#print axioms OddGreedy.PowerTest.Returns.gain
#check @OddGreedy.PowerTest.Returns.boundary
#print axioms OddGreedy.PowerTest.Returns.boundary
#check @OddGreedy.PowerTest.Returns.regularCheck
#print axioms OddGreedy.PowerTest.Returns.regularCheck
#check @OddGreedy.PowerTest.Returns.checked
#print axioms OddGreedy.PowerTest.Returns.checked
#check @OddGreedy.PowerTest.Returns.constants
#print axioms OddGreedy.PowerTest.Returns.constants
#check @OddGreedy.PowerTest.Returns.pathRegular
#print axioms OddGreedy.PowerTest.Returns.pathRegular
#check @OddGreedy.PowerTest.Returns.regular
#print axioms OddGreedy.PowerTest.Returns.regular
#check @OddGreedy.PowerTest.Returns.gap
#print axioms OddGreedy.PowerTest.Returns.gap
#check @OddGreedy.PowerTest.Returns.chord
#print axioms OddGreedy.PowerTest.Returns.chord
#check @OddGreedy.PowerTest.Returns.chords
#print axioms OddGreedy.PowerTest.Returns.chords
#check @OddGreedy.PowerTest.Returns.matchBlock
#print axioms OddGreedy.PowerTest.Returns.matchBlock
#check @OddGreedy.PowerTest.Returns.secant_eq
#print axioms OddGreedy.PowerTest.Returns.secant_eq
#check @OddGreedy.PowerTest.Returns.product_eq
#print axioms OddGreedy.PowerTest.Returns.product_eq
#check @OddGreedy.PowerTest.Returns.cop_prod
#print axioms OddGreedy.PowerTest.Returns.cop_prod
#check @OddGreedy.PowerTest.Returns.chords_unit
#print axioms OddGreedy.PowerTest.Returns.chords_unit
#check @OddGreedy.PowerTest.Returns.factors
#print axioms OddGreedy.PowerTest.Returns.factors
#check @OddGreedy.PowerTest.Returns.transport
#print axioms OddGreedy.PowerTest.Returns.transport
#check @OddGreedy.PowerTest.Returns.match_iff
#print axioms OddGreedy.PowerTest.Returns.match_iff
#check @OddGreedy.PowerTest.Returns.code_dvd
#print axioms OddGreedy.PowerTest.Returns.code_dvd
#check @OddGreedy.PowerTest.Returns.prefix_iff
#print axioms OddGreedy.PowerTest.Returns.prefix_iff
#check @OddGreedy.PowerTest.Returns.cover
#print axioms OddGreedy.PowerTest.Returns.cover
#check @OddGreedy.PowerTest.Returns.seed
#print axioms OddGreedy.PowerTest.Returns.seed
#check @OddGreedy.PowerTest.Returns.refine_cover
#print axioms OddGreedy.PowerTest.Returns.refine_cover
#check @OddGreedy.PowerTest.Returns.crt
#print axioms OddGreedy.PowerTest.Returns.crt
#check @OddGreedy.PowerTest.Returns.merge
#print axioms OddGreedy.PowerTest.Returns.merge
#check @OddGreedy.PowerTest.Returns.merged
#print axioms OddGreedy.PowerTest.Returns.merged
#check @OddGreedy.PowerTest.Returns.replayPrime
#print axioms OddGreedy.PowerTest.Returns.replayPrime
#check @OddGreedy.PowerTest.Returns.replay
#print axioms OddGreedy.PowerTest.Returns.replay
#check @OddGreedy.PowerTest.Returns.replay_ok
#print axioms OddGreedy.PowerTest.Returns.replay_ok
#check @OddGreedy.PowerTest.Returns.screen
#print axioms OddGreedy.PowerTest.Returns.screen
#check @OddGreedy.PowerTest.Returns.excluded
#print axioms OddGreedy.PowerTest.Returns.excluded
#check @OddGreedy.PowerTest.Returns.parameter_lower
#print axioms OddGreedy.PowerTest.Returns.parameter_lower
#check @OddGreedy.PowerTest.Windows.Alternating
#print axioms OddGreedy.PowerTest.Windows.Alternating
#check @OddGreedy.PowerTest.Windows.parity_pair
#print axioms OddGreedy.PowerTest.Windows.parity_pair
#check @OddGreedy.PowerTest.Windows.parity_many
#print axioms OddGreedy.PowerTest.Windows.parity_many
#check @OddGreedy.PowerTest.Windows.parity_incompatible
#print axioms OddGreedy.PowerTest.Windows.parity_incompatible
#check @OddGreedy.PowerTest.Windows.Small
#print axioms OddGreedy.PowerTest.Windows.Small
#check @OddGreedy.PowerTest.Windows.Small.rational
#print axioms OddGreedy.PowerTest.Windows.Small.rational
#check @OddGreedy.PowerTest.Windows.Small.push
#print axioms OddGreedy.PowerTest.Windows.Small.push
#check @OddGreedy.PowerTest.Windows.Small.vanish
#print axioms OddGreedy.PowerTest.Windows.Small.vanish
#check @OddGreedy.PowerTest.Windows.incompatible
#print axioms OddGreedy.PowerTest.Windows.incompatible
#check @OddGreedy.PowerTest.Windows.scale_le
#print axioms OddGreedy.PowerTest.Windows.scale_le
#check @OddGreedy.PowerTest.Windows.size
#print axioms OddGreedy.PowerTest.Windows.size
#check @OddGreedy.PowerTest.Windows.suffix
#print axioms OddGreedy.PowerTest.Windows.suffix
#check @OddGreedy.PowerTest.Windows.aligned
#print axioms OddGreedy.PowerTest.Windows.aligned
#check @OddGreedy.PowerTest.Windows.shifted
#print axioms OddGreedy.PowerTest.Windows.shifted
#check @OddGreedy.PowerTest.Windows.squared
#print axioms OddGreedy.PowerTest.Windows.squared
#check @OddGreedy.PowerTest.Windows.near
#print axioms OddGreedy.PowerTest.Windows.near
#check @OddGreedy.PowerTest.Windows.push_height
#print axioms OddGreedy.PowerTest.Windows.push_height
#check @OddGreedy.PowerTest.Windows.finite_value
#print axioms OddGreedy.PowerTest.Windows.finite_value
#check @OddGreedy.PowerTest.Windows.cluster
#print axioms OddGreedy.PowerTest.Windows.cluster
#check @OddGreedy.PowerTest.Windows.bounded_symbol
#print axioms OddGreedy.PowerTest.Windows.bounded_symbol
#check @OddGreedy.PowerTest.Windows.common_tail
#print axioms OddGreedy.PowerTest.Windows.common_tail
#check @OddGreedy.PowerTest.Windows.EventuallyPeriodic
#print axioms OddGreedy.PowerTest.Windows.EventuallyPeriodic
#check @OddGreedy.PowerTest.Windows.finite_tails
#print axioms OddGreedy.PowerTest.Windows.finite_tails
#check @OddGreedy.PowerTest.Windows.algebraic_measure
#print axioms OddGreedy.PowerTest.Windows.algebraic_measure
#check @OddGreedy.PowerTest.Windows.Bound
#print axioms OddGreedy.PowerTest.Windows.Bound
#check @OddGreedy.PowerTest.Windows.test_dyadic_measure
#print axioms OddGreedy.PowerTest.Windows.test_dyadic_measure
#check @OddGreedy.PowerTest.Windows.periodic_cycle
#print axioms OddGreedy.PowerTest.Windows.periodic_cycle
#check @OddGreedy.PowerTest.Windows.cycles_measure
#print axioms OddGreedy.PowerTest.Windows.cycles_measure
#check @OddGreedy.PowerTest.Windows.heightAtMost
#print axioms OddGreedy.PowerTest.Windows.heightAtMost
#check @OddGreedy.PowerTest.Windows.crossing
#print axioms OddGreedy.PowerTest.Windows.crossing
#check @OddGreedy.PowerTest.Windows.local_step
#print axioms OddGreedy.PowerTest.Windows.local_step
#check @OddGreedy.PowerTest.Windows.deriv_height
#print axioms OddGreedy.PowerTest.Windows.deriv_height
#check @OddGreedy.PowerTest.Windows.toEval
#print axioms OddGreedy.PowerTest.Windows.toEval
#check @OddGreedy.PowerTest.Windows.nearby_root
#print axioms OddGreedy.PowerTest.Windows.nearby_root
#check @OddGreedy.PowerTest.Windows.root_house
#print axioms OddGreedy.PowerTest.Windows.root_house
#check @OddGreedy.PowerTest.Windows.small_of_root
#print axioms OddGreedy.PowerTest.Windows.small_of_root
#check @OddGreedy.PowerTest.Windows.value_of_separation
#print axioms OddGreedy.PowerTest.Windows.value_of_separation
#check @OddGreedy.PowerTest.Windows.polynomial_symbol
#print axioms OddGreedy.PowerTest.Windows.polynomial_symbol
#check @OddGreedy.PowerTest.Windows.polynomial_measure
#print axioms OddGreedy.PowerTest.Windows.polynomial_measure
#check @OddGreedy.PowerTest.Returns.floor0
#print axioms OddGreedy.PowerTest.Returns.floor0
#check @OddGreedy.PowerTest.Returns.bound0
#print axioms OddGreedy.PowerTest.Returns.bound0
#check @OddGreedy.PowerTest.Returns.floor1
#print axioms OddGreedy.PowerTest.Returns.floor1
#check @OddGreedy.PowerTest.Returns.bound1
#print axioms OddGreedy.PowerTest.Returns.bound1
#check @OddGreedy.PowerTest.Returns.floor2
#print axioms OddGreedy.PowerTest.Returns.floor2
#check @OddGreedy.PowerTest.Returns.bound2
#print axioms OddGreedy.PowerTest.Returns.bound2
#check @OddGreedy.PowerTest.Returns.floor3
#print axioms OddGreedy.PowerTest.Returns.floor3
#check @OddGreedy.PowerTest.Returns.bound3
#print axioms OddGreedy.PowerTest.Returns.bound3
#check @OddGreedy.PowerTest.Returns.floor4
#print axioms OddGreedy.PowerTest.Returns.floor4
#check @OddGreedy.PowerTest.Returns.bound4
#print axioms OddGreedy.PowerTest.Returns.bound4
#check @OddGreedy.PowerTest.Returns.advance
#print axioms OddGreedy.PowerTest.Returns.advance
#check @OddGreedy.PowerTest.Returns.input23
#print axioms OddGreedy.PowerTest.Returns.input23
#check @OddGreedy.PowerTest.Returns.ramified23
#print axioms OddGreedy.PowerTest.Returns.ramified23
#check @OddGreedy.PowerTest.Returns.unit23
#print axioms OddGreedy.PowerTest.Returns.unit23
#check @OddGreedy.PowerTest.Returns.unit17
#print axioms OddGreedy.PowerTest.Returns.unit17
#check @OddGreedy.PowerTest.Returns.phaseSeven17
#print axioms OddGreedy.PowerTest.Returns.phaseSeven17
#check @OddGreedy.PowerTest.Returns.gap_pos
#print axioms OddGreedy.PowerTest.Returns.gap_pos
#check @OddGreedy.PowerTest.Returns.chord_pos
#print axioms OddGreedy.PowerTest.Returns.chord_pos
#check @OddGreedy.PowerTest.Returns.valuation
#print axioms OddGreedy.PowerTest.Returns.valuation
#check @OddGreedy.PowerTest.Returns.level
#print axioms OddGreedy.PowerTest.Returns.level
#check @OddGreedy.PowerTest.Returns.val_turn
#print axioms OddGreedy.PowerTest.Returns.val_turn
#check @OddGreedy.PowerTest.Returns.gain23
#print axioms OddGreedy.PowerTest.Returns.gain23
#check @OddGreedy.PowerTest.Returns.gain17
#print axioms OddGreedy.PowerTest.Returns.gain17
#check @OddGreedy.PowerTest.Returns.binarySlope
#print axioms OddGreedy.PowerTest.Returns.binarySlope
#check @OddGreedy.PowerTest.Returns.binaryTable
#print axioms OddGreedy.PowerTest.Returns.binaryTable
#check @OddGreedy.PowerTest.Returns.binary_chord
#print axioms OddGreedy.PowerTest.Returns.binary_chord
#check @OddGreedy.PowerTest.Returns.binary_iff
#print axioms OddGreedy.PowerTest.Returns.binary_iff
#check @OddGreedy.PowerTest.Returns.binary_step
#print axioms OddGreedy.PowerTest.Returns.binary_step
#check @OddGreedy.PowerTest.Returns.loss
#print axioms OddGreedy.PowerTest.Returns.loss
#check @OddGreedy.PowerTest.Returns.loss_exact
#print axioms OddGreedy.PowerTest.Returns.loss_exact
#check @OddGreedy.PowerTest.Returns.binary_match
#print axioms OddGreedy.PowerTest.Returns.binary_match
#check @OddGreedy.PowerTest.Returns.binary_gain
#print axioms OddGreedy.PowerTest.Returns.binary_gain
#check @OddGreedy.PowerTest.Returns.binary_prefix
#print axioms OddGreedy.PowerTest.Returns.binary_prefix
#check @OddGreedy.PowerTest.Returns.simple_binary
#print axioms OddGreedy.PowerTest.Returns.simple_binary
#check @OddGreedy.PowerTest.Returns.deep_binary
#print axioms OddGreedy.PowerTest.Returns.deep_binary
#check @OddGreedy.PowerTest.Returns.binary_one
#print axioms OddGreedy.PowerTest.Returns.binary_one
#check @OddGreedy.PowerTest.Returns.roll
#print axioms OddGreedy.PowerTest.Returns.roll
#check @OddGreedy.PowerTest.Returns.Reads
#print axioms OddGreedy.PowerTest.Returns.Reads
#check @OddGreedy.PowerTest.Returns.roll_ok
#print axioms OddGreedy.PowerTest.Returns.roll_ok
#check @OddGreedy.PowerTest.Returns.read_ok
#print axioms OddGreedy.PowerTest.Returns.read_ok
#check @OddGreedy.PowerTest.Returns.return_ok
#print axioms OddGreedy.PowerTest.Returns.return_ok
#check @OddGreedy.PowerTest.Returns.digit23
#print axioms OddGreedy.PowerTest.Returns.digit23
#check @OddGreedy.PowerTest.Returns.next23
#print axioms OddGreedy.PowerTest.Returns.next23
#check @OddGreedy.PowerTest.Returns.critical23
#print axioms OddGreedy.PowerTest.Returns.critical23
#check @OddGreedy.PowerTest.Returns.four23
#print axioms OddGreedy.PowerTest.Returns.four23
#check @OddGreedy.PowerTest.Returns.digit_bound
#print axioms OddGreedy.PowerTest.Returns.digit_bound
#check @OddGreedy.PowerTest.Returns.check23
#print axioms OddGreedy.PowerTest.Returns.check23
#check @OddGreedy.PowerTest.Returns.step23
#print axioms OddGreedy.PowerTest.Returns.step23
#check @OddGreedy.PowerTest.Returns.after_four
#print axioms OddGreedy.PowerTest.Returns.after_four
#check @OddGreedy.PowerTest.Returns.digits_period_three
#print axioms OddGreedy.PowerTest.Returns.digits_period_three
#check @OddGreedy.PowerTest.Returns.exclude23
#print axioms OddGreedy.PowerTest.Returns.exclude23
#check @OddGreedy.PowerTest.Returns.isometry23
#print axioms OddGreedy.PowerTest.Returns.isometry23
#check @OddGreedy.PowerTest.Returns.fixedBits
#print axioms OddGreedy.PowerTest.Returns.fixedBits
#check @OddGreedy.PowerTest.Returns.fixed32
#print axioms OddGreedy.PowerTest.Returns.fixed32
#check @OddGreedy.PowerTest.Returns.isometry2
#print axioms OddGreedy.PowerTest.Returns.isometry2
#check @OddGreedy.PowerTest.Returns.critical17
#print axioms OddGreedy.PowerTest.Returns.critical17
#check @OddGreedy.PowerTest.Returns.digit17
#print axioms OddGreedy.PowerTest.Returns.digit17
#check @OddGreedy.PowerTest.Returns.next17
#print axioms OddGreedy.PowerTest.Returns.next17
#check @OddGreedy.PowerTest.Returns.fixed17
#print axioms OddGreedy.PowerTest.Returns.fixed17
#check @OddGreedy.PowerTest.Returns.start17
#print axioms OddGreedy.PowerTest.Returns.start17
#check @OddGreedy.PowerTest.Returns.six17
#print axioms OddGreedy.PowerTest.Returns.six17
#check @OddGreedy.PowerTest.Returns.digit17_bound
#print axioms OddGreedy.PowerTest.Returns.digit17_bound
#check @OddGreedy.PowerTest.Returns.split17
#print axioms OddGreedy.PowerTest.Returns.split17
#check @OddGreedy.PowerTest.Returns.check17
#print axioms OddGreedy.PowerTest.Returns.check17
#check @OddGreedy.PowerTest.Returns.step17
#print axioms OddGreedy.PowerTest.Returns.step17
#check @OddGreedy.PowerTest.Returns.persistent17
#print axioms OddGreedy.PowerTest.Returns.persistent17
#check @OddGreedy.PowerTest.Returns.six_steps
#print axioms OddGreedy.PowerTest.Returns.six_steps
#check @OddGreedy.PowerTest.Returns.matching17
#print axioms OddGreedy.PowerTest.Returns.matching17
#check @OddGreedy.PowerTest.Returns.exclude17
#print axioms OddGreedy.PowerTest.Returns.exclude17
#check @OddGreedy.PowerTest.Returns.isometry17
#print axioms OddGreedy.PowerTest.Returns.isometry17
#check @OddGreedy.PowerTest.Returns.test_dichotomy17
#print axioms OddGreedy.PowerTest.Returns.test_dichotomy17
#check @OddGreedy.PowerTest.Returns.compare
#print axioms OddGreedy.PowerTest.Returns.compare
#check @OddGreedy.PowerTest.Returns.permanent
#print axioms OddGreedy.PowerTest.Returns.permanent
#check @OddGreedy.PowerTest.Returns.select
#print axioms OddGreedy.PowerTest.Returns.select
#check @OddGreedy.PowerTest.Returns.square_step
#print axioms OddGreedy.PowerTest.Returns.square_step
#check @OddGreedy.PowerTest.Returns.grow_gap
#print axioms OddGreedy.PowerTest.Returns.grow_gap
#check @OddGreedy.PowerTest.Returns.extras
#print axioms OddGreedy.PowerTest.Returns.extras
#check @OddGreedy.PowerTest.Returns.obstacle_primes
#print axioms OddGreedy.PowerTest.Returns.obstacle_primes
#check @OddGreedy.PowerTest.Returns.wide_factor
#print axioms OddGreedy.PowerTest.Returns.wide_factor
#check @OddGreedy.PowerTest.Returns.test_many_primes
#print axioms OddGreedy.PowerTest.Returns.test_many_primes
#check @OddGreedy.PowerTest.Returns.gain_data
#print axioms OddGreedy.PowerTest.Returns.gain_data
#check @OddGreedy.PowerTest.Returns.together
#print axioms OddGreedy.PowerTest.Returns.together
#check @OddGreedy.PowerTest.Returns.test_joint
#print axioms OddGreedy.PowerTest.Returns.test_joint
#check @OddGreedy.PowerTest.Windows.denominator_band
#print axioms OddGreedy.PowerTest.Windows.denominator_band
#check @OddGreedy.PowerTest.Windows.ValueBound
#print axioms OddGreedy.PowerTest.Windows.ValueBound
#check @OddGreedy.PowerTest.Windows.polynomial_band
#print axioms OddGreedy.PowerTest.Windows.polynomial_band
#check @OddGreedy.PowerTest.Windows.bracket
#print axioms OddGreedy.PowerTest.Windows.bracket
#check @OddGreedy.PowerTest.Windows.at_every_height
#print axioms OddGreedy.PowerTest.Windows.at_every_height
#check @OddGreedy.PowerTest.Windows.comparable
#print axioms OddGreedy.PowerTest.Windows.comparable
#check @OddGreedy.PowerTest.Windows.joint_measure
#print axioms OddGreedy.PowerTest.Windows.joint_measure
#check @OddGreedy.PowerTest.Jets.B
#print axioms OddGreedy.PowerTest.Jets.B
#check @OddGreedy.PowerTest.Jets.value
#print axioms OddGreedy.PowerTest.Jets.value
#check @OddGreedy.PowerTest.Jets.tangent
#print axioms OddGreedy.PowerTest.Jets.tangent
#check @OddGreedy.PowerTest.Jets.second
#print axioms OddGreedy.PowerTest.Jets.second
#check @OddGreedy.PowerTest.Jets.value_step
#print axioms OddGreedy.PowerTest.Jets.value_step
#check @OddGreedy.PowerTest.Jets.tangent_step
#print axioms OddGreedy.PowerTest.Jets.tangent_step
#check @OddGreedy.PowerTest.Jets.second_step
#print axioms OddGreedy.PowerTest.Jets.second_step
#check @OddGreedy.PowerTest.Jets.compose
#print axioms OddGreedy.PowerTest.Jets.compose
#check @OddGreedy.PowerTest.Jets.iterate
#print axioms OddGreedy.PowerTest.Jets.iterate
#check @OddGreedy.PowerTest.Jets.chain_rule
#print axioms OddGreedy.PowerTest.Jets.chain_rule
#check @OddGreedy.PowerTest.Jets.back
#print axioms OddGreedy.PowerTest.Jets.back
#check @OddGreedy.PowerTest.Jets.digits
#print axioms OddGreedy.PowerTest.Jets.digits
#check @OddGreedy.PowerTest.Jets.integral
#print axioms OddGreedy.PowerTest.Jets.integral
#check @OddGreedy.PowerTest.Jets.Law
#print axioms OddGreedy.PowerTest.Jets.Law
#check @OddGreedy.PowerTest.Jets.orbit
#print axioms OddGreedy.PowerTest.Jets.orbit
#check @OddGreedy.PowerTest.Jets.recovered
#print axioms OddGreedy.PowerTest.Jets.recovered
#check @OddGreedy.PowerTest.Jets.den_frac
#print axioms OddGreedy.PowerTest.Jets.den_frac
#check @OddGreedy.PowerTest.Jets.den_full
#print axioms OddGreedy.PowerTest.Jets.den_full
#check @OddGreedy.PowerTest.Jets.slope
#print axioms OddGreedy.PowerTest.Jets.slope
#check @OddGreedy.PowerTest.Jets.firstNum
#print axioms OddGreedy.PowerTest.Jets.firstNum
#check @OddGreedy.PowerTest.Jets.secondNum
#print axioms OddGreedy.PowerTest.Jets.secondNum
#check @OddGreedy.PowerTest.Jets.leading_pos
#print axioms OddGreedy.PowerTest.Jets.leading_pos
#check @OddGreedy.PowerTest.Jets.first_step
#print axioms OddGreedy.PowerTest.Jets.first_step
#check @OddGreedy.PowerTest.Jets.fractions
#print axioms OddGreedy.PowerTest.Jets.fractions
#check @OddGreedy.PowerTest.Jets.denominators
#print axioms OddGreedy.PowerTest.Jets.denominators
#check @OddGreedy.PowerTest.Jets.dyad
#print axioms OddGreedy.PowerTest.Jets.dyad
#check @OddGreedy.PowerTest.Jets.coeff
#print axioms OddGreedy.PowerTest.Jets.coeff
#check @OddGreedy.PowerTest.Jets.half
#print axioms OddGreedy.PowerTest.Jets.half
#check @OddGreedy.PowerTest.Jets.rate
#print axioms OddGreedy.PowerTest.Jets.rate
#check @OddGreedy.PowerTest.Jets.guard
#print axioms OddGreedy.PowerTest.Jets.guard
#check @OddGreedy.PowerTest.Jets.mask
#print axioms OddGreedy.PowerTest.Jets.mask
#check @OddGreedy.PowerTest.Jets.localSlope
#print axioms OddGreedy.PowerTest.Jets.localSlope
#check @OddGreedy.PowerTest.Jets.part
#print axioms OddGreedy.PowerTest.Jets.part
#check @OddGreedy.PowerTest.Jets.removed
#print axioms OddGreedy.PowerTest.Jets.removed
#check @OddGreedy.PowerTest.Jets.kept
#print axioms OddGreedy.PowerTest.Jets.kept
#check @OddGreedy.PowerTest.Jets.loss
#print axioms OddGreedy.PowerTest.Jets.loss
#check @OddGreedy.PowerTest.Jets.residue
#print axioms OddGreedy.PowerTest.Jets.residue
#check @OddGreedy.PowerTest.Jets.split_c
#print axioms OddGreedy.PowerTest.Jets.split_c
#check @OddGreedy.PowerTest.Jets.slope_eq
#print axioms OddGreedy.PowerTest.Jets.slope_eq
#check @OddGreedy.PowerTest.Jets.slope_pos
#print axioms OddGreedy.PowerTest.Jets.slope_pos
#check @OddGreedy.PowerTest.Jets.rate_pos
#print axioms OddGreedy.PowerTest.Jets.rate_pos
#check @OddGreedy.PowerTest.Jets.mask_data
#print axioms OddGreedy.PowerTest.Jets.mask_data
#check @OddGreedy.PowerTest.Jets.no_mask
#print axioms OddGreedy.PowerTest.Jets.no_mask
#check @OddGreedy.PowerTest.Jets.removed_dvd
#print axioms OddGreedy.PowerTest.Jets.removed_dvd
#check @OddGreedy.PowerTest.Jets.remove_mul
#print axioms OddGreedy.PowerTest.Jets.remove_mul
#check @OddGreedy.PowerTest.Jets.clean_part
#print axioms OddGreedy.PowerTest.Jets.clean_part
#check @OddGreedy.PowerTest.Jets.kept_iff
#print axioms OddGreedy.PowerTest.Jets.kept_iff
#check @OddGreedy.PowerTest.Jets.regular_unit
#print axioms OddGreedy.PowerTest.Jets.regular_unit
#check @OddGreedy.PowerTest.Jets.kept_unit
#print axioms OddGreedy.PowerTest.Jets.kept_unit
#check @OddGreedy.PowerTest.Jets.period_product
#print axioms OddGreedy.PowerTest.Jets.period_product
#check @OddGreedy.PowerTest.Jets.leading_prod
#print axioms OddGreedy.PowerTest.Jets.leading_prod
#check @OddGreedy.PowerTest.Jets.period_data
#print axioms OddGreedy.PowerTest.Jets.period_data
#check @OddGreedy.PowerTest.Jets.loss_pos
#print axioms OddGreedy.PowerTest.Jets.loss_pos
#check @OddGreedy.PowerTest.Jets.factored
#print axioms OddGreedy.PowerTest.Jets.factored
#check @OddGreedy.PowerTest.Jets.adjusted_iff
#print axioms OddGreedy.PowerTest.Jets.adjusted_iff
#check @OddGreedy.PowerTest.Jets.raw_den
#print axioms OddGreedy.PowerTest.Jets.raw_den
#check @OddGreedy.PowerTest.Jets.loss_zero
#print axioms OddGreedy.PowerTest.Jets.loss_zero
#check @OddGreedy.PowerTest.Jets.half_dvd
#print axioms OddGreedy.PowerTest.Jets.half_dvd
#check @OddGreedy.PowerTest.Jets.half_units
#print axioms OddGreedy.PowerTest.Jets.half_units
#check @OddGreedy.PowerTest.Jets.stay_even
#print axioms OddGreedy.PowerTest.Jets.stay_even
#check @OddGreedy.PowerTest.Jets.odd_all
#print axioms OddGreedy.PowerTest.Jets.odd_all
#check @OddGreedy.PowerTest.Jets.to_path
#print axioms OddGreedy.PowerTest.Jets.to_path
#check @OddGreedy.PowerTest.Jets.Legal
#print axioms OddGreedy.PowerTest.Jets.Legal
#check @OddGreedy.PowerTest.Jets.ReturnsWithJet
#print axioms OddGreedy.PowerTest.Jets.ReturnsWithJet
#check @OddGreedy.PowerTest.Jets.digits_eq
#print axioms OddGreedy.PowerTest.Jets.digits_eq
#check @OddGreedy.PowerTest.Jets.path_jet
#print axioms OddGreedy.PowerTest.Jets.path_jet
#check @OddGreedy.PowerTest.Jets.legal_iff
#print axioms OddGreedy.PowerTest.Jets.legal_iff
#check @OddGreedy.PowerTest.Jets.proposition_one
#print axioms OddGreedy.PowerTest.Jets.proposition_one
#check @OddGreedy.PowerTest.Jets.test_legal
#print axioms OddGreedy.PowerTest.Jets.test_legal
#check @OddGreedy.PowerTest.Jets.legal_has_test
#print axioms OddGreedy.PowerTest.Jets.legal_has_test
#check @OddGreedy.PowerTest.Jets.prime
#print axioms OddGreedy.PowerTest.Jets.prime
#check @OddGreedy.PowerTest.Jets.start
#print axioms OddGreedy.PowerTest.Jets.start
#check @OddGreedy.PowerTest.Jets.order
#print axioms OddGreedy.PowerTest.Jets.order
#check @OddGreedy.PowerTest.Jets.defect
#print axioms OddGreedy.PowerTest.Jets.defect
#check @OddGreedy.PowerTest.Jets.ratios
#print axioms OddGreedy.PowerTest.Jets.ratios
#check @OddGreedy.PowerTest.Jets.core
#print axioms OddGreedy.PowerTest.Jets.core
#check @OddGreedy.PowerTest.Jets.run
#print axioms OddGreedy.PowerTest.Jets.run
#check @OddGreedy.PowerTest.Jets.finish
#print axioms OddGreedy.PowerTest.Jets.finish
#check @OddGreedy.PowerTest.Jets.certificate
#print axioms OddGreedy.PowerTest.Jets.certificate
#check @OddGreedy.PowerTest.Jets.run_correct
#print axioms OddGreedy.PowerTest.Jets.run_correct
#check @OddGreedy.PowerTest.Jets.ratio_lock
#print axioms OddGreedy.PowerTest.Jets.ratio_lock
#check @OddGreedy.PowerTest.Jets.unit_first
#print axioms OddGreedy.PowerTest.Jets.unit_first
#check @OddGreedy.PowerTest.Jets.unit_core
#print axioms OddGreedy.PowerTest.Jets.unit_core
#check @OddGreedy.PowerTest.Jets.val_den
#print axioms OddGreedy.PowerTest.Jets.val_den
#check @OddGreedy.PowerTest.Jets.second_fraction
#print axioms OddGreedy.PowerTest.Jets.second_fraction
#check @OddGreedy.PowerTest.Jets.double_pole
#print axioms OddGreedy.PowerTest.Jets.double_pole
#check @OddGreedy.PowerTest.Jets.carry
#print axioms OddGreedy.PowerTest.Jets.carry
#check @OddGreedy.PowerTest.Jets.binary_carry
#print axioms OddGreedy.PowerTest.Jets.binary_carry
#check @OddGreedy.PowerTest.Jets.first_carry
#print axioms OddGreedy.PowerTest.Jets.first_carry
#check @OddGreedy.PowerTest.Jets.row
#print axioms OddGreedy.PowerTest.Jets.row
#check @OddGreedy.PowerTest.Jets.center_rows
#print axioms OddGreedy.PowerTest.Jets.center_rows
#check @OddGreedy.PowerTest.Jets.curvature
#print axioms OddGreedy.PowerTest.Jets.curvature
#check @OddGreedy.PowerTest.Jets.curvature_difference
#print axioms OddGreedy.PowerTest.Jets.curvature_difference
#check @OddGreedy.PowerTest.Jets.curvature_unit
#print axioms OddGreedy.PowerTest.Jets.curvature_unit
#check @OddGreedy.PowerTest.Jets.rowFirst
#print axioms OddGreedy.PowerTest.Jets.rowFirst
#check @OddGreedy.PowerTest.Jets.rowSecond
#print axioms OddGreedy.PowerTest.Jets.rowSecond
#check @OddGreedy.PowerTest.Jets.row_formula
#print axioms OddGreedy.PowerTest.Jets.row_formula
#check @OddGreedy.PowerTest.Jets.FullRow
#print axioms OddGreedy.PowerTest.Jets.FullRow
#check @OddGreedy.PowerTest.Jets.prime_large
#print axioms OddGreedy.PowerTest.Jets.prime_large
#check @OddGreedy.PowerTest.Jets.three_rows
#print axioms OddGreedy.PowerTest.Jets.three_rows
#check @OddGreedy.PowerTest.Jets.filtered_rows
#print axioms OddGreedy.PowerTest.Jets.filtered_rows
#check @OddGreedy.PowerTest.Jets.test_carry_rows
#print axioms OddGreedy.PowerTest.Jets.test_carry_rows
#check @OddGreedy.PowerTest.Jets.quadratic_sum
#print axioms OddGreedy.PowerTest.Jets.quadratic_sum
#check @OddGreedy.PowerTest.Jets.order_cast
#print axioms OddGreedy.PowerTest.Jets.order_cast
#check @OddGreedy.PowerTest.Jets.indexFactor
#print axioms OddGreedy.PowerTest.Jets.indexFactor
#check @OddGreedy.PowerTest.Jets.moments
#print axioms OddGreedy.PowerTest.Jets.moments
#check @OddGreedy.PowerTest.Jets.scaledSecond
#print axioms OddGreedy.PowerTest.Jets.scaledSecond
#check @OddGreedy.PowerTest.Jets.scaled_formula
#print axioms OddGreedy.PowerTest.Jets.scaled_formula
#check @OddGreedy.PowerTest.Jets.trace_cancellation
#print axioms OddGreedy.PowerTest.Jets.trace_cancellation
#check @OddGreedy.PowerTest.Jets.carry_cancellation
#print axioms OddGreedy.PowerTest.Jets.carry_cancellation
#check @OddGreedy.PowerTest.Pade.shift
#print axioms OddGreedy.PowerTest.Pade.shift
#check @OddGreedy.PowerTest.Pade.axis
#print axioms OddGreedy.PowerTest.Pade.axis
#check @OddGreedy.PowerTest.Pade.coord
#print axioms OddGreedy.PowerTest.Pade.coord
#check @OddGreedy.PowerTest.Pade.normalized
#print axioms OddGreedy.PowerTest.Pade.normalized
#check @OddGreedy.PowerTest.Pade.centered
#print axioms OddGreedy.PowerTest.Pade.centered
#check @OddGreedy.PowerTest.Pade.coeff
#print axioms OddGreedy.PowerTest.Pade.coeff
#check @OddGreedy.PowerTest.Pade.Col
#print axioms OddGreedy.PowerTest.Pade.Col
#check @OddGreedy.PowerTest.Pade.translated
#print axioms OddGreedy.PowerTest.Pade.translated
#check @OddGreedy.PowerTest.Pade.column
#print axioms OddGreedy.PowerTest.Pade.column
#check @OddGreedy.PowerTest.Pade.relation
#print axioms OddGreedy.PowerTest.Pade.relation
#check @OddGreedy.PowerTest.Pade.even_relation
#print axioms OddGreedy.PowerTest.Pade.even_relation
#check @OddGreedy.PowerTest.Pade.affine_pade
#print axioms OddGreedy.PowerTest.Pade.affine_pade
#check @OddGreedy.PowerTest.Windows.FourSmall
#print axioms OddGreedy.PowerTest.Windows.FourSmall
#check @OddGreedy.PowerTest.Windows.NontrivialForm
#print axioms OddGreedy.PowerTest.Windows.NontrivialForm
#check @OddGreedy.PowerTest.Windows.sparse
#print axioms OddGreedy.PowerTest.Windows.sparse
#check @OddGreedy.PowerTest.Windows.sparse_data
#print axioms OddGreedy.PowerTest.Windows.sparse_data
#check @OddGreedy.PowerTest.Windows.realForm
#print axioms OddGreedy.PowerTest.Windows.realForm
#check @OddGreedy.PowerTest.Windows.liftForm
#print axioms OddGreedy.PowerTest.Windows.liftForm
#check @OddGreedy.PowerTest.Windows.lift_eval
#print axioms OddGreedy.PowerTest.Windows.lift_eval
#check @OddGreedy.PowerTest.Windows.lift_data
#print axioms OddGreedy.PowerTest.Windows.lift_data
#check @OddGreedy.PowerTest.Windows.JetBound
#print axioms OddGreedy.PowerTest.Windows.JetBound
#check @OddGreedy.PowerTest.Windows.real_jet_measure
#print axioms OddGreedy.PowerTest.Windows.real_jet_measure
#check @OddGreedy.PowerTest.Windows.cycle_jet_measure
#print axioms OddGreedy.PowerTest.Windows.cycle_jet_measure
#check @OddGreedy.PowerTest.Windows.parameter_jet_measure
#print axioms OddGreedy.PowerTest.Windows.parameter_jet_measure
#check @OddGreedy.PowerTest.Jets.num_growth
#print axioms OddGreedy.PowerTest.Jets.num_growth
#check @OddGreedy.PowerTest.Jets.leading_le
#print axioms OddGreedy.PowerTest.Jets.leading_le
#check @OddGreedy.PowerTest.Jets.size0
#print axioms OddGreedy.PowerTest.Jets.size0
#check @OddGreedy.PowerTest.Jets.size1
#print axioms OddGreedy.PowerTest.Jets.size1
#check @OddGreedy.PowerTest.Jets.size2
#print axioms OddGreedy.PowerTest.Jets.size2
#check @OddGreedy.PowerTest.Jets.heights
#print axioms OddGreedy.PowerTest.Jets.heights
#check @OddGreedy.PowerTest.Jets.discrepancy
#print axioms OddGreedy.PowerTest.Jets.discrepancy
#check @OddGreedy.PowerTest.Jets.constantTerm
#print axioms OddGreedy.PowerTest.Jets.constantTerm
#check @OddGreedy.PowerTest.Jets.clear_jet
#print axioms OddGreedy.PowerTest.Jets.clear_jet
#check @OddGreedy.PowerTest.Jets.cleared_small
#print axioms OddGreedy.PowerTest.Jets.cleared_small
#check @OddGreedy.PowerTest.Jets.joint_jet_measure
#print axioms OddGreedy.PowerTest.Jets.joint_jet_measure
#check @OddGreedy.PowerTest.Jets.Alg
#print axioms OddGreedy.PowerTest.Jets.Alg
#check @OddGreedy.PowerTest.Jets.embed
#print axioms OddGreedy.PowerTest.Jets.embed
#check @OddGreedy.PowerTest.Jets.consecutiveTerms
#print axioms OddGreedy.PowerTest.Jets.consecutiveTerms
#check @OddGreedy.PowerTest.Jets.nonconstant
#print axioms OddGreedy.PowerTest.Jets.nonconstant
#check @OddGreedy.PowerTest.Jets.combined
#print axioms OddGreedy.PowerTest.Jets.combined
#check @OddGreedy.PowerTest.Jets.joint_transcendence
#print axioms OddGreedy.PowerTest.Jets.joint_transcendence
#check @OddGreedy.PowerTest.Jets.enters
#print axioms OddGreedy.PowerTest.Jets.enters
#check @OddGreedy.PowerTest.Jets.lattice
#print axioms OddGreedy.PowerTest.Jets.lattice
#check @OddGreedy.PowerTest.Jets.integral_returns
#print axioms OddGreedy.PowerTest.Jets.integral_returns
#check @OddGreedy.PowerTest.Jets.fails_slope
#print axioms OddGreedy.PowerTest.Jets.fails_slope
#check @OddGreedy.PowerTest.Jets.wandering
#print axioms OddGreedy.PowerTest.Jets.wandering
#check @OddGreedy.PowerTest.Jets.fromTurn
#print axioms OddGreedy.PowerTest.Jets.fromTurn
#check @OddGreedy.PowerTest.Jets.shifted_path
#print axioms OddGreedy.PowerTest.Jets.shifted_path
#check @OddGreedy.PowerTest.Jets.exact_secant
#print axioms OddGreedy.PowerTest.Jets.exact_secant
#check @OddGreedy.PowerTest.Jets.secant_close
#print axioms OddGreedy.PowerTest.Jets.secant_close
#check @OddGreedy.PowerTest.Jets.same_val
#print axioms OddGreedy.PowerTest.Jets.same_val
#check @OddGreedy.PowerTest.Jets.metric
#print axioms OddGreedy.PowerTest.Jets.metric
#check @OddGreedy.PowerTest.Jets.isometry
#print axioms OddGreedy.PowerTest.Jets.isometry
#check @OddGreedy.PowerTest.Jets.binary_04
#print axioms OddGreedy.PowerTest.Jets.binary_04
#check @OddGreedy.PowerTest.Jets.settled
#print axioms OddGreedy.PowerTest.Jets.settled
#check @OddGreedy.PowerTest.Jets.fixedSlope
#print axioms OddGreedy.PowerTest.Jets.fixedSlope
#check @OddGreedy.PowerTest.Jets.fixedRoll
#print axioms OddGreedy.PowerTest.Jets.fixedRoll
#check @OddGreedy.PowerTest.Jets.fixed_read
#print axioms OddGreedy.PowerTest.Jets.fixed_read
#check @OddGreedy.PowerTest.Jets.fixed_chord
#print axioms OddGreedy.PowerTest.Jets.fixed_chord
#check @OddGreedy.PowerTest.Jets.match_three
#print axioms OddGreedy.PowerTest.Jets.match_three
#check @OddGreedy.PowerTest.Jets.sum_fixed
#print axioms OddGreedy.PowerTest.Jets.sum_fixed
#check @OddGreedy.PowerTest.Jets.fourth
#print axioms OddGreedy.PowerTest.Jets.fourth
#check @OddGreedy.PowerTest.Jets.third
#print axioms OddGreedy.PowerTest.Jets.third
#check @OddGreedy.PowerTest.Unified.symExp
#print axioms OddGreedy.PowerTest.Unified.symExp
#check @OddGreedy.PowerTest.Unified.jetExp
#print axioms OddGreedy.PowerTest.Unified.jetExp
#check @OddGreedy.PowerTest.Unified.SymbolBounds
#print axioms OddGreedy.PowerTest.Unified.SymbolBounds
#check @OddGreedy.PowerTest.Unified.WindowJets
#print axioms OddGreedy.PowerTest.Unified.WindowJets
#check @OddGreedy.PowerTest.Unified.PeriodBounds
#print axioms OddGreedy.PowerTest.Unified.PeriodBounds
#check @OddGreedy.PowerTest.Unified.AvoidsSlices
#print axioms OddGreedy.PowerTest.Unified.AvoidsSlices
#check @OddGreedy.PowerTest.Unified.test_avoids
#print axioms OddGreedy.PowerTest.Unified.test_avoids
#check @OddGreedy.PowerTest.Unified.Support
#print axioms OddGreedy.PowerTest.Unified.Support
#check @OddGreedy.PowerTest.Unified.Profile
#print axioms OddGreedy.PowerTest.Unified.Profile
#check @OddGreedy.PowerTest.Unified.profile
#print axioms OddGreedy.PowerTest.Unified.profile
#check @OddGreedy.PowerTest.Unified.large_wave
#print axioms OddGreedy.PowerTest.Unified.large_wave
#check @OddGreedy.PowerTest.Unified.bits
#print axioms OddGreedy.PowerTest.Unified.bits
#check @OddGreedy.PowerTest.Unified.floorB
#print axioms OddGreedy.PowerTest.Unified.floorB
#check @OddGreedy.PowerTest.Unified.irrationalExp
#print axioms OddGreedy.PowerTest.Unified.irrationalExp
#check @OddGreedy.PowerTest.Unified.jointExp
#print axioms OddGreedy.PowerTest.Unified.jointExp
#check @OddGreedy.PowerTest.Unified.test_size
#print axioms OddGreedy.PowerTest.Unified.test_size
#check @OddGreedy.PowerTest.Unified.degree256
#print axioms OddGreedy.PowerTest.Unified.degree256
#check @OddGreedy.PowerTest.Unified.OutsideFactors
#print axioms OddGreedy.PowerTest.Unified.OutsideFactors
#check @OddGreedy.PowerTest.Unified.JetLocks
#print axioms OddGreedy.PowerTest.Unified.JetLocks
#check @OddGreedy.PowerTest.Unified.LocalLaws
#print axioms OddGreedy.PowerTest.Unified.LocalLaws
#check @OddGreedy.PowerTest.Unified.CycleCandidate
#print axioms OddGreedy.PowerTest.Unified.CycleCandidate
#check @OddGreedy.PowerTest.Unified.floor_peak
#print axioms OddGreedy.PowerTest.Unified.floor_peak
#check @OddGreedy.PowerTest.Unified.candidate
#print axioms OddGreedy.PowerTest.Unified.candidate
#check @OddGreedy.PowerTest.Unified.cycle_restart
#print axioms OddGreedy.PowerTest.Unified.cycle_restart
#check @OddGreedy.PowerTest.Unified.HighExclusion
#print axioms OddGreedy.PowerTest.Unified.HighExclusion
#check @OddGreedy.PowerTest.Unified.CycleExclusion
#print axioms OddGreedy.PowerTest.Unified.CycleExclusion
#check @OddGreedy.PowerTest.Unified.forty_two_measured
#print axioms OddGreedy.PowerTest.Unified.forty_two_measured
#check @OddGreedy.PowerTest.Unified.exclude_restarts
#print axioms OddGreedy.PowerTest.Unified.exclude_restarts
#check @OddGreedy.PowerTest.Unified.unrestricted_measured_jets
#print axioms OddGreedy.PowerTest.Unified.unrestricted_measured_jets
#check @OddGreedy.PowerTest.Unified.ReturnJet
#print axioms OddGreedy.PowerTest.Unified.ReturnJet
#check @OddGreedy.PowerTest.Unified.return_jet
#print axioms OddGreedy.PowerTest.Unified.return_jet
#check @OddGreedy.PowerTest.Unified.two_jet_iff
#print axioms OddGreedy.PowerTest.Unified.two_jet_iff
#check @OddGreedy.PowerTest.Unified.IntegerExclusion
#print axioms OddGreedy.PowerTest.Unified.IntegerExclusion
#check @OddGreedy.PowerTest.Unified.integer_iff
#print axioms OddGreedy.PowerTest.Unified.integer_iff
#check @OddGreedy.PowerTest.Unified.unrestricted_integer_jets
#print axioms OddGreedy.PowerTest.Unified.unrestricted_integer_jets
#check @OddGreedy.PowerTest.unrestricted_round_three_support
#print axioms OddGreedy.PowerTest.unrestricted_round_three_support
#check @OddGreedy.GlobalWave.test_wave_center_residual_transcendental
#print axioms OddGreedy.GlobalWave.test_wave_center_residual_transcendental
#check @OddGreedy.DirectSlices.erdos_282_two_div_odd_slice
#print axioms OddGreedy.DirectSlices.erdos_282_two_div_odd_slice
#check @OddGreedy.DirectSlices.erdos_282_three_div_odd_slice
#print axioms OddGreedy.DirectSlices.erdos_282_three_div_odd_slice
#check @OddGreedy.DirectSlices.erdos_282_four_div_four_step_slice
#print axioms OddGreedy.DirectSlices.erdos_282_four_div_four_step_slice
