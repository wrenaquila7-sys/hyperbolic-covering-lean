module

public import Hyperbolic.SliceExample
public import Hyperbolic.DualCheck
public import Hyperbolic.LawStability
public import Hyperbolic.MetricIdeal
public import Hyperbolic.MetricTiling
public import Hyperbolic.MetricResults
public import Hyperbolic.SliceRepair
public import Hyperbolic.Automatic
public import Hyperbolic.EqualityReduction
public import Hyperbolic.SampleVersions
public import Hyperbolic.Stability
public import Hyperbolic.MetricCovers
public import Hyperbolic.Global
public import Hyperbolic.ModelVolumes
public import Hyperbolic.CountMean
public import Hyperbolic.Decomposition
public import Hyperbolic.TransportMean
public import Hyperbolic.ClosedSimplex
public import Hyperbolic.ExhaustionCheck

/-! Public results. Start with MetricStatement, MetricIdealStatement
and MetricGlobalStatement for the bounds, TilingStatement for the
decomposition and LawStatement for stability and the equality reduction.
Statement gives the original local tests in cone coordinates. -/

@[expose] public section

#check Hyp.fixed_mean
#check Hyp.ball_bound
#check Hyp.ideal_bound
#check Hyp.regular_at
#check Hyp.regular_mean
#check Hyp.regular_ideal
#check Hyp.finite_equality
#check Hyp.ideal_equality
#check Hyp.finite_enclosed
#check Hyp.common_covers
#check Hyp.congruent_iff
#check Hyp.closed_density
#check Hyp.finite_sectors
#check Hyp.ideal_sectors
#check Hyp.covering_bound
#check Hyp.slice_counterexample
#check Hyp.slice_finite
#check Hyp.decomposition_bound
#check Hyp.counting_bound
#check Hyp.measurable_listing
#check Hyp.enumerate_ae
#check Hyp.exists_frame
#check Hyp.angular_area
#check Hyp.klein_mass
#check Hyp.klein_simplex
#check Hyp.klein_density
#check Hyp.geometric_ball
#check Hyp.geometric_ideal
#check Hyp.compact_incidence_iff
#check Hyp.GeometricCover.listing
#check Hyp.covering_measure_iff
#check Hyp.global_bound
#check Hyp.hyperboloidHomeomorph
#check Hyp.on_line
#check Hyp.Motion.isometry
#check Hyp.extend_isometry
#check Hyp.closed_ball
#check Hyp.closed_ball_injective
#check Hyp.busemann_limit
#check Hyp.horoball_iff
#check Hyp.unique_horoball
#check Hyp.metric_ball_cover
#check Hyp.metric_horoball_cover
#check Hyp.averaging_identity
#check Hyp.stability
#check Hyp.borel_density
#check Hyp.borel_gain
#check Hyp.borel_error
#check Hyp.BorelSample.mean
#check Hyp.equality_reduction
#check Hyp.automatic_finiteness
#check Hyp.unrestricted_bound
#check Hyp.horoball_distance
#check Hyp.slice_metric
#check Hyp.klein_chart
#check Hyp.klein_differentiable
#check Hyp.klein_fderiv
#check Hyp.klein_metric
#check Hyp.klein_positive
#check Hyp.klein_volume_element
#check Hyp.klein_as_metric_volume
#check Hyp.metric_speed
#check Hyp.klein_speed
#check Hyp.induced_volume
#check Hyp.project_point
#check Hyp.project_ideal
#check Hyp.klein_hull
#check Hyp.klein_interior
#check Hyp.radial_isometry
#check Hyp.radial_velocity
#check Hyp.radial_complete
#check Hyp.geodesic_angle
#check Hyp.regular_centre
#check Hyp.circumradius
#check Hyp.metric_volume
#check Hyp.metric_enclosed
#check Hyp.metric_ball_bound
#check Hyp.regular_event
#check Hyp.law_stability
#check Hyp.volumeOf_simplex
#check Hyp.density_of_members
#check Hyp.metric_invariant_iff
#check Hyp.ball_config_iff
#check Hyp.horo_config_iff
#check Hyp.ideal_reference
#check Hyp.metric_global_bound
#check Hyp.metric_ideal_bound
#check Hyp.boundary_unattained
#check Hyp.dual_sign
#check Hyp.covering_exists
#check Hyp.slice_in_cover
#check Hyp.assigned_ratio
#check Hyp.metric_ball_decomposition
#check Hyp.metric_horo_decomposition
#check Hyp.metric_fixed_mean
