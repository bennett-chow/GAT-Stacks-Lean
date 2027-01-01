import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.Riemannian
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.Descent
import DifferentialGeometry.Geometry.Metric.Sphere.FreeOrthogonalAction

/-! The sharp bound for the group of the original round spherical link. -/
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Integral.Measure DifferentialGeometry.Geometry Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem round_action_range_free (Q : RoundSphereQuotient V 3) (A : Q.ρ.range) (ha : A ≠ 1)
    (x : V) (hx : A.val x = x) : x = 0 := by
  obtain ⟨γ,hγ⟩ := A.property
  by_contra hx₀
  let z : sphere (0 : V) 1 := ⟨‖x‖⁻¹ • x,by rw [mem_sphere_zero_iff_norm,norm_smul]; simp [hx₀]⟩
  have hfix : sphereDiffeo (n := 3) (Q.ρ γ) z = z := by
    apply Subtype.ext
    change Q.ρ γ (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x
    rw [map_smul,hγ,hx]
  have h := Q.action_free γ z hfix
  apply ha
  apply Subtype.ext
  rw [← hγ,h,map_one]
  rfl

theorem round_action_card_range (Q : RoundSphereQuotient V 3) :
    Nat.card Q.Γ = Nat.card Q.ρ.range := by
  have hi := orth_rep_injective_of_free_sphere_action Q.ρ Q.action_free
  exact Nat.card_congr (Equiv.ofBijective Q.ρ.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h),Q.ρ.rangeRestrict_surjective⟩)

/-- The estimate uses the group and basepoint realized by the pointed cone.
The numerical constant is the volume of the ordinary Euclidean unit four-ball. -/
theorem round_group_order_mul_noncollapse_le (Q : RoundSphereQuotient V 3) [Fintype Q.ρ.range]
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 4) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hc : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 ≤ v) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p (orbitProjection Q.ρ.range 0) →
    (Nat.card Q.Γ : ℝ) * v ≤ euclideanUnitBallVolume 4 := by
  have hl (d : ℝ) (hd : 0 < d) : ∀ᶠ i in atTop, RicciBoundedBelow (g i) ((4-1:ℕ) * (-d)) := by
    filter_upwards [hRic,hδ.eventually_lt_const (by positivity : 0 < 3*d)] with i hi hi'
    have h := ricciBoundedBelow_of_metricRicci_norm_le (g i) (3*d)
      (fun x => (hi x).trans hi'.le)
    convert h using 1
    norm_num
  rw [round_action_card_range,Nat.card_eq_fintype_card]
  exact group_order_mul_noncollapse_le_euclidean_unitVolume M g hc hl (by decide) Q.ρ.range
    (round_action_range_free Q) p hv

end DifferentialGeometry.FourManifold
