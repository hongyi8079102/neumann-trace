import Audit
import Lean.Util.CollectAxioms

/- Run with Lake after building Audit. This checks the current results.
   Release.lean separately requires both final theorems with no extra inputs. -/
#print PlaneWave.Admissible
#print PlaneWave.neumannLevel
#print PlaneWave.below
#print PlaneWave.CountingClaim
#print PlaneWave.traceLaw
#print PlaneWave.traceRatio
#print PlaneWave.bestRatio
#print PlaneWave.traceConstant
#print PlaneWave.TraceClaim
#check @PlaneWave.planar_count
#check @PlaneWave.planar_trace
#check @PlaneWave.lower_bounds_of_scalar_bands
#print Upper.limitK
#print Upper.totalMass
#print Upper.totalEnergy
#print Upper.dualValue
#print Upper.witnessBound
#print PlaneWave.radialTransfer
#check @Upper.good_pos
#check @Upper.rem_hs
#check @Upper.coercivity
#check @Upper.continuous_dual
#check @Upper.scaled_dual
#check @PlaneWave.high_ratio_gives_measure
#check @PlaneWave.ceiling_of_transfer
#check @PlaneWave.both_of_inputs
#check @PlaneWave.cov_stability
#check @PlaneWave.three_lower
#check @PlaneWave.uniform_model
#print PlaneWave.Stripes
#print PlaneWave.SoftRadial
#check @PlaneWave.both_of_models
#check @PlaneWave.three_lens
#check @PlaneWave.count_three
#check @PlaneWave.trace_three
#check @PlaneWave.both_above_three
#check @PlaneWave.tail_fraction
#check @PlaneWave.env_global
#check @PlaneWave.five_pos
#print PlaneWave.rowIdentity
#print PlaneWave.globalIdentities
#check @PlaneWave.high_count_of_identities
#check @PlaneWave.both_of_global
#check @PlaneWave.global_done
#check @PlaneWave.lens_high
#check @PlaneWave.count_high
#check @PlaneWave.trace_high
#check @PlaneWave.both_after_high

#print PlaneWave.finiteAlgebra
#print PlaneWave.middleAlgebra
#check @PlaneWave.cap_polynomial_bound
#check @PlaneWave.scalar_approx
#check @PlaneWave.sqrt_top
#check @PlaneWave.finite_floor
#check @PlaneWave.finite_polynomial_scalar
#check @PlaneWave.lens_middle
#check @PlaneWave.lower_of_polynomials
#check @PlaneWave.both_of_polynomials

#check @PlaneWave.Projective.sound
#check @PlaneWave.Projective.square_sound
#check @PlaneWave.middle_done
#check @PlaneWave.count_all
#check @PlaneWave.trace_lower
#check @PlaneWave.trace_all
#check @PlaneWave.trace_of_upper

#print PlaneWave.BallDensity
#print PlaneWave.densityEnergy
#print PlaneWave.DensityRadial
#check @PlaneWave.smooth_square
#check @PlaneWave.smooth_modes
#check @PlaneWave.smooth_reduction
#check @PlaneWave.soft_of_density
#check @PlaneWave.trace_of_density

#print PlaneWave.shellEnergy
#print PlaneWave.frozenEnergy
#print PlaneWave.shellProfile
#check @PlaneWave.shell_schur
#check @PlaneWave.shell_exact
#check @PlaneWave.shell_operator_limit
#check @PlaneWave.shellCoercive
#check @PlaneWave.radialPart_mass
#check @PlaneWave.angular_projection
#check @PlaneWave.shell_limit
#check @PlaneWave.halfLine_projection
#check @Upper.depth_L2
#check @Upper.mass_convergence

#print PlaneWave.freezeConstant
#print PlaneWave.tiltStep
#check @PlaneWave.ball_depth
#check @PlaneWave.field_mass
#check @PlaneWave.field_norm
#check @PlaneWave.freeze_energy
#check @PlaneWave.density_projection
#check @PlaneWave.density_radial
#check @PlaneWave.trace_of_stripes
example : PlaneWave.DensityRadial := PlaneWave.density_radial

#print Mosaic.BinaryField
#print Mosaic.joint
#print Mosaic.LocalPatterns
#print Mosaic.RellichPieces
#print Mosaic.LocalLaw
#check @Mosaic.round_labels
#check @Mosaic.all_offsets
#check @Mosaic.offset_envelope
#check @Mosaic.spatial_error
#check @Mosaic.realize
#check @Mosaic.cube_limit
#check @Mosaic.ball_ratio
#check @Mosaic.joined_pieces
#check @Mosaic.stage
#check @Mosaic.stripes_of_local
#check @Mosaic.trace_of_local
#check @Mosaic.partition_ae
#check @Mosaic.joint_continuous
#check @Mosaic.sample_patterns
#check @Mosaic.local_of_field
#check @Mosaic.stripes_of_field
#check @Mosaic.trace_of_field

#print Mosaic.ConvexRellich
#print Mosaic.arc
#print Mosaic.mode
#check @Mosaic.finite_push
#check @Mosaic.binary_push
#check @Mosaic.slope_mode
#check @Mosaic.mode_integral
#check @Mosaic.primitive_energy
#check @Mosaic.coeff_interval
#check @Mosaic.coeff_nonzero
#check @Mosaic.phase_series
#check @Mosaic.phase_mean
#check @Mosaic.binary_field
#check @Mosaic.joint_zero
#check @Mosaic.stripe_mass
#check @Mosaic.stripes_of_compact
#check @Mosaic.trace_of_compact
#check @Mosaic.part_weak
#check @Mosaic.part_ball
#check @Mosaic.patch_cont
#check @Mosaic.restore
#check @Mosaic.compact_union
#check @Mosaic.rellich_pieces
#check @Mosaic.stripes_of_convex
#check @Mosaic.trace_of_convex
example (d : ℕ) : Mosaic.BinaryField d := Mosaic.binary_field d

#print PlaneWave.CompactH1
#check @Rellich.moment
#check @Rellich.half_estimate
#check @Rellich.cost_total
#check @Rellich.eventual_bound
#check @Rellich.approximation
#check @Rellich.blur_limit
#check @Rellich.inner_balls
#check @Rellich.interior_deriv
#check @Rellich.poincare
#check @Rellich.mesh_exists
#check @Rellich.split_energy
#check @Rellich.cell_error
#check @Rellich.approximate
#check @Rellich.energy_totallyBounded
#check @Rellich.convex_rellich
#check @Rellich.stripes
#check @Rellich.trace_of_witness
example (d : ℕ) : Mosaic.ConvexRellich d := Rellich.convex_rellich d
example : Upper.witnessBound → PlaneWave.TraceClaim := Rellich.trace_of_witness

#print GlobalDual.moments
#print GlobalDual.actionIdentity
#check @GlobalDual.dual_point
#check @GlobalDual.trace_by_trial
#check @GlobalDual.trace_of_score
#check @GlobalDual.piece_error
#check @GlobalDual.model_error
#check @GlobalDual.residual_error
#check @GlobalDual.trace_of_moments
#check @GlobalDual.candidate_norm
#check @GlobalDual.line_integral
#check @GlobalDual.square_integral
#check @GlobalDual.real_moments
#check @GlobalDual.raw_eq
#check @GlobalDual.translate_moment
#check @GlobalDual.series_sound
#check @GlobalDual.action_full
#check @GlobalDual.short_sound
#check @GlobalDual.model_identity
#check @GlobalDual.trace_of_action
#check @PlaneWave.trace_bounds
example : PlaneWave.TraceClaim := PlaneWave.trace_bounds

open Lean
set_option maxHeartbeats 0
run_cmd do
  let names := [``PlaneWave.planar_count, ``PlaneWave.planar_trace,
    ``Upper.coercivity, ``Upper.continuous_dual, ``Upper.scaled_dual,
    ``PlaneWave.high_ratio_gives_measure, ``PlaneWave.both_of_inputs, ``PlaneWave.both_of_models,
    ``PlaneWave.count_three, ``PlaneWave.trace_three, ``PlaneWave.both_above_three,
    ``PlaneWave.high_count_of_identities, ``PlaneWave.both_of_global,
    ``PlaneWave.global_done, ``PlaneWave.lens_high, ``PlaneWave.count_high, ``PlaneWave.trace_high, ``PlaneWave.both_after_high,
    ``PlaneWave.cap_polynomial_bound, ``PlaneWave.scalar_approx, ``PlaneWave.sqrt_top, ``PlaneWave.finite_floor, ``PlaneWave.finite_polynomial_scalar, ``PlaneWave.lens_middle, ``PlaneWave.lower_of_polynomials, ``PlaneWave.both_of_polynomials,
    ``PlaneWave.Projective.sound, ``PlaneWave.Projective.square_sound, ``PlaneWave.middle_done, ``PlaneWave.count_all, ``PlaneWave.trace_lower, ``PlaneWave.trace_all, ``PlaneWave.trace_of_upper,
    ``PlaneWave.smooth_square, ``PlaneWave.smooth_modes, ``PlaneWave.smooth_reduction, ``PlaneWave.soft_of_density, ``PlaneWave.trace_of_density,
    ``PlaneWave.shell_schur, ``PlaneWave.shell_exact, ``PlaneWave.shell_operator_limit, ``PlaneWave.shellCoercive, ``PlaneWave.radialPart_mass, ``PlaneWave.angular_projection, ``PlaneWave.shell_limit, ``PlaneWave.halfLine_projection, ``Upper.depth_L2, ``Upper.mass_convergence,
    ``PlaneWave.ball_depth, ``PlaneWave.field_mass, ``PlaneWave.field_norm, ``PlaneWave.freeze_energy, ``PlaneWave.density_projection, ``PlaneWave.density_radial, ``PlaneWave.trace_of_stripes,
    ``Mosaic.round_labels, ``Mosaic.all_offsets, ``Mosaic.offset_envelope, ``Mosaic.spatial_error, ``Mosaic.realize, ``Mosaic.cube_limit, ``Mosaic.ball_ratio, ``Mosaic.joined_pieces, ``Mosaic.stage, ``Mosaic.stripes_of_local, ``Mosaic.trace_of_local, ``Mosaic.partition_ae, ``Mosaic.joint_continuous, ``Mosaic.sample_patterns, ``Mosaic.local_of_field, ``Mosaic.stripes_of_field, ``Mosaic.trace_of_field,
    ``Mosaic.finite_push, ``Mosaic.binary_push, ``Mosaic.slope_mode, ``Mosaic.mode_integral, ``Mosaic.primitive_energy, ``Mosaic.coeff_interval, ``Mosaic.coeff_nonzero, ``Mosaic.phase_series, ``Mosaic.phase_mean, ``Mosaic.binary_field, ``Mosaic.joint_zero, ``Mosaic.stripe_mass, ``Mosaic.stripes_of_compact, ``Mosaic.trace_of_compact, ``Mosaic.part_weak, ``Mosaic.part_ball, ``Mosaic.patch_cont, ``Mosaic.restore, ``Mosaic.compact_union, ``Mosaic.rellich_pieces, ``Mosaic.stripes_of_convex, ``Mosaic.trace_of_convex,
    ``Rellich.moment, ``Rellich.half_estimate, ``Rellich.cost_total, ``Rellich.eventual_bound, ``Rellich.approximation, ``Rellich.blur_limit, ``Rellich.inner_balls, ``Rellich.interior_deriv, ``Rellich.poincare, ``Rellich.mesh_exists, ``Rellich.split_energy, ``Rellich.cell_error, ``Rellich.approximate, ``Rellich.energy_totallyBounded, ``Rellich.convex_rellich, ``Rellich.stripes, ``Rellich.trace_of_witness,
    ``GlobalDual.dual_point, ``GlobalDual.trace_by_trial, ``GlobalDual.trace_of_score, ``GlobalDual.piece_error, ``GlobalDual.model_error, ``GlobalDual.residual_error, ``GlobalDual.trace_of_moments, ``GlobalDual.candidate_norm, ``GlobalDual.line_integral, ``GlobalDual.square_integral, ``GlobalDual.real_moments, ``GlobalDual.raw_eq, ``GlobalDual.translate_moment, ``GlobalDual.series_sound, ``GlobalDual.action_full, ``GlobalDual.short_sound, ``GlobalDual.model_identity, ``GlobalDual.trace_of_action, ``PlaneWave.trace_bounds]
  let (_, s) := ((names.forM CollectAxioms.collect).run (← getEnv)).run {}
  for ax in s.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"Unexpected axiom {ax}"
  logInfo m!"Selected results checked. Dependencies: {s.axioms}"
  logInfo "count_all has no extra inputs. density_radial is closed. binary_field is closed. convex_rellich and stripes are closed. trace_bounds has no extra inputs."
