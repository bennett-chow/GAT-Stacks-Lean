/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityWeakHeatTestGapCost
import RicciFlow.VolumeDichotomy.RegularityWeakHeatRetainedSlice

/-! # The integrated retained-time identity for each member of the simultaneous test family -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The model heat equation on smooth complementary intervals, together
with the raw Baire jet bounds on retained slices, yields the actual signed
identity on the patch. The set, interval and bound precede all tests. -/
theorem SingleHeatCoordinateTest.saturated_family_retained_patch
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) (p : M)
    {ε r c d : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn (fun t => κ p t) ε r Y)
    (hcd : c < d) (hband : Icc c d ⊆ Icc (-ε⁻¹) (-ε)) {O : Set M} (hO : IsOpen O)
    {S V : Set (Ioo c d)} (hSc : IsClosed S) (hV : V.OrdConnected) {L : ℝ} :
    let q := (r ^ 2)⁻¹
    let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
    let u := fun t x => r⁻¹ * Y (t / q) x
    (∀ t ∈ S ∩ V, ∀ s ∈ Icc c d, ∀ x ∈ O, |deriv (fun τ => u τ x) t.val| ≤ L ∧
      normGradSqFun (G s) (u t.val) x ≤ L ∧ |laplacian (LeviCivita (G s)) (G s) (u t.val) x| ≤ L) →
    (∀ a ∈ Ioo c d, ∀ b ∈ Ioo c d, a < b → Disjoint (Subtype.val '' S) (Ioo a b) →
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (Ioo a b ×ˢ O)) →
    ∀ i : RegularityWeakHeatSaturatedFamilyIndex (E := E) (Ioo c d) O,
      WeakHeatTimeRetainedIdentityPatch (regularitySaturatedFamilySamples (G 0) u (Ioo c d) O i)
        (regularitySaturatedFamilySources (G 0) G u (Ioo c d) O i) S V := by
  intro q G u hL hgood i
  let φ := i.2
  let m := (i.1 : ℝ)+1
  have hm : 0 < m := by dsimp [m]; positivity
  let F := fun t x => regularityValueTruncation m (u t x)*φ.val t x
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (G 0)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite _
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let P := Prod.snd '' tsupport (uncurry φ.val)
  have hP : IsCompact P := φ.property.2.1.image continuous_snd
  let B := Subtype.val '' (S ∩ V)
  have hBJ : B ⊆ Icc c d := by
    rintro b ⟨t,_,rfl⟩
    exact Ioo_subset_Icc_self t.property
  have hs (b : ℝ) (hb : b ∈ B) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u b) := by
    have hj := hband (hBJ hb)
    have htime : b / q ∈ Icc (-ε⁻¹*r ^ 2) (-ε*r ^ 2) := by
      rw [show b / q = b*r ^ 2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right hj.1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right hj.2 (sq_nonneg _)⟩
    exact contMDiff_const.mul (hY.spatial_smooth _ htime)
  have ht (b : ℝ) (hb : b ∈ B) (x : M) := ((hY.unit_tests.1 b (hband (hBJ hb))).2 x).1
  obtain ⟨w,hw,hgap⟩ := SingleHeatCoordinateTest.exists_saturated_test_gap_cost κ hmin p hY hcd
    hband hO hBJ φ hm (by
      rintro a ⟨t,ht,rfl⟩ s hsj x hx
      exact (hL t ht s hsj x hx).2)
  obtain ⟨D,hcont,hz,hd,hdc,hdz,hbd⟩ := regularity_saturated_test_retained_derivative_data
    G hBJ hs ht φ hm (by
      rintro a ⟨t,hb,rfl⟩ x hx
      exact (hL t hb t.val (Ioo_subset_Icc_self t.property) x hx).1)
  have hU (t : ℝ) : regularitySaturatedFamilySamples (G 0) u (Ioo c d) O i t =
      ∫ x, F t x ∂μ := regularity_saturated_sample_eq_full (G 0) u φ i.1 t
  intro s hsV t htV hst
  let K := weakHeatTimeRetainedBetween S s.val t.val
  have hK : IsCompact K := weakHeatTimeRetainedBetween_isCompact hSc s.property t.property
  have hKB : K ⊆ B := by
    rintro y ⟨⟨v,hv,rfl⟩,hI⟩
    exact ⟨v,⟨hv,hV.out hsV.2 htV.2 hI⟩,rfl⟩
  have hsK : s.val ∈ K := ⟨⟨s,hsV.1,rfl⟩,le_rfl,hst⟩
  have htK : t.val ∈ K := ⟨⟨t,htV.1,rfl⟩,hst,le_rfl⟩
  simp only [hU]
  apply retained_spatial_pairing_identity_of_common_gap_cost μ hK hP hsK htK hst
    inter_subset_right F
    (fun v hv => hcont v (hKB hv)) (fun v hv => hz v (hKB hv))
    (fun v hv => hd v (hKB hv)) (fun v hv => hdc v (hKB hv))
    (fun v hv => hdz v (hKB hv)) (fun v hv => hbd v (hKB hv))
    (fun v hv => regularity_saturated_source_eq_integral_slice_derivative (G 0) G
      (hs v (hKB hv)) (ht v (hKB hv)) φ i.1)
    (hw.mono_set (Icc_subset_Icc s.property.1.le t.property.2.le))
  intro α
  have ha : α.1.1 ∈ K := α.2.1
  have hb : α.1.2 ∈ K := α.2.2.1
  have hKJ : K ⊆ Ioo c d := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := hz.1
    exact v.property
  have hdis : Disjoint (Subtype.val '' S) (Ioo α.1.1 α.1.2) := by
    apply disjoint_left.mpr
    intro y hyS hy
    exact disjoint_left.mp α.2.2.2.2
      (show y ∈ K from ⟨hyS,ha.2.1.trans hy.1.le,hy.2.le.trans hb.2.2⟩) hy
  exact hgap α.1.1 (hKB ha) α.1.2 (hBJ (hKB hb)) α.2.2.2.1
    (hgood α.1.1 (hKJ ha) α.1.2 (hKJ hb) α.2.2.2.1 hdis)

end RicciFlow.VolumeDichotomy
