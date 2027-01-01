import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ConeTerminalExclusion

/-!
# The radial Ricci derivative on a regular terminal cone
At a smooth cone point, the cone Euler vector gives a single fixed tangent
vector with Ricci value zero at the terminal time and left time derivative
twice the scalar curvature. A positive scalar therefore forces negative
Ricci in this direction for every sufficiently near preceding time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Bundle TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.ConeRadialRicci

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The tangent vector lives in the original manifold at the fixed point x.
No curvature sign assumption is needed for the value or for the derivative. -/
theorem radial_ricci_value_and_left_derivative
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {U : Set M} (cone : DifferentialGeometry.Geometry.Riemannian.ConeChart.{u, 0, 0, v} 2
      (S.base.metric b) U) {x : M} (hx : x ∈ U) :
    ∃ V : TangentSpace I3 x, S.ricci b x (vec2 V V) = 0 ∧
      HasDerivWithinAt (fun s => S.ricci s x (vec2 V V))
        (2 * metricScalarAt (S.base.metric b) x) (Iic b) b := by
  let : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) (by decide)
  have : NeZero (Module.finrank ℝ ThreeSpace) := by
    change NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    rw [finrank_euclideanSpace_fin]
    infer_instance
  obtain ⟨W, hxW, _, Z, hZ⟩ := cone.exists_concurrent_field hx
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 W.isOpen)
  let : IsManifold I3 1 W := IsManifold.of_le (I := I3) (M := W) (n := ∞) (by decide)
  let y : W := ⟨x, hxW⟩
  let SW := solutionOnRestrictOpen S W
  let V := mfderiv I3 I3 (Subtype.val : W → M) y (Z y)
  have hrestrict : ∀ s, SW.ricci s y (vec2 (Z y) (Z y)) = S.ricci s x (vec2 V V) := by
    intro s
    change metricRicciAt ((S.base.metric s).restrictOpen W) y _ = metricRicciAt _ x _
    rw [← metricRicci_apply, metricRicci_restrictOpen_eval, metricRicci_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hconcurrent : ∀ᶠ z in 𝓝 y, ∀ w : TangentSpace I3 z, metricCov (SW.base.metric b) Z z w = w :=
    Eventually.of_forall hZ
  have hSW := isSolutionOn_restrictOpen S hS W
  have hd := ricciPair_hasDerivWithinAt_terminal_of_rhsContinuous
    SW hSW hab hslab hreg y (Z y) (Z y)
    (solution_ricciPairRHS_continuousWithinAt_terminal SW hSW hab hslab hreg y (Z y) (Z y))
  rw [ricciPairRHS_concurrent SW b Z hconcurrent] at hd
  change HasDerivWithinAt _ (2 * metricScalarAt ((S.base.metric b).restrictOpen W) y) _ _ at hd
  rw [metricScalarAt_restrictOpen] at hd
  refine ⟨V, (hrestrict b).symm.trans ?_, ?_⟩
  · exact metricRicci_concurrent_eq_zero (SW.base.metric b) Z hconcurrent (Z y)
  · simpa only [hrestrict] using hd

/-- At a positive-scalar cone point, the same fixed vector has negative Ricci
curvature at all sufficiently close earlier times. -/
theorem negative_radial_ricci_before_positive_cone
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {U : Set M} (cone : DifferentialGeometry.Geometry.Riemannian.ConeChart.{u, 0, 0, v} 2
      (S.base.metric b) U) {x : M} (hx : x ∈ U)
    (hpos : 0 < metricScalarAt (S.base.metric b) x) :
    ∃ V : TangentSpace I3 x, S.ricci b x (vec2 V V) = 0 ∧
      ∀ᶠ s in 𝓝[<] b, S.ricci s x (vec2 V V) < 0 := by
  obtain ⟨V, hzero, hd⟩ := radial_ricci_value_and_left_derivative S hS hab hslab hreg cone hx
  refine ⟨V, hzero, ?_⟩
  let F := fun s => S.ricci s x (vec2 V V)
  have hslope : Tendsto (slope F b) (𝓝[<] b) (𝓝 (2 * metricScalarAt (S.base.metric b) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Iio b)).mp (hd.mono Iio_subset_Iic_self)
  have hderiv : 0 < 2 * metricScalarAt (S.base.metric b) x := by positivity
  filter_upwards [hslope.eventually_const_lt hderiv, self_mem_nhdsWithin] with s hquot hs
  change s < b at hs
  rw [slope_def_field, show F b = 0 from hzero, sub_zero] at hquot
  have hdenom : ¬ 0 < s - b := not_lt_of_ge (sub_nonpos.mpr hs.le)
  exact ((div_pos_iff.mp hquot).resolve_left (fun h => hdenom h.2)).1

end RicciFlow.Book.ConeRadialRicci
