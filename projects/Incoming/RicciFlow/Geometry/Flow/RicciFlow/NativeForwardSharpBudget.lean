/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpContraction
import RicciFlow.Geometry.Flow.RicciFlow.NativeSharpLocalQuotientMass
import RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

/-! # Ambient terminal norm control for the original compact data -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}


private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Extend the square-root weighted value into one fixed Hilbert space. -/
def nativeForwardSharpBudgetContract (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT) : Prop :=
  let q := S.family.metric c
  let φ := fun x : U => Real.sqrt (k c (x : M))
  let J := (exists_unique_native_vector_open_extension q U).choose
  ∃ B : ℝ, ∃ hB : 0 ≤ B, ∃ hs : ContMDiff I 𝓘(ℝ) ∞ φ, ∃ ha : ∀ x, |φ x| ≤ B,
    let W := vectorL2Mul (q.restrictOpen U) φ hs B hB ha
    ∀ (s : ℝ) (ht : s ∈ Ioo (c - T) c),
      let g := S.family.metric s
      let G := vectorL2MetricEquiv (q.restrictOpen U) (g.restrictOpen U)
        (F.metricBound s (Ioo_subset_Icc_self ht))
      let EU := (exists_unique_native_vector_open_extension g U).choose
      let hb0 : 0 < c - s := sub_pos.mpr ht.2
      let hbT : c - s ≤ T := (sub_lt_comm.mp ht.1).le
      let z : Icc (0 : ℝ) (c - s) := ⟨0, le_rfl, hb0.le⟩
      let d : Icc (0 : ℝ) (c - s) := ⟨c - s, hb0.le, le_rfl⟩
      ∀ (V : TopologicalSpace.Opens M) [SigmaCompactSpace V], V ≤ U →
        let gV := g.restrictOpen V
        let EV := (exists_unique_native_vector_open_extension g V).choose
        ∀ (Y : compactlySupportedSmoothTangentSections (I := I) (M := V)) u,
          nativeForwardSharpTrace (solutionOnRestrictOpen S U) hT F hb0 hbT u →
          EU (G (u d)) = EV (compactVectorToL2 gV Y) →
          ‖J (W (u z))‖ ^ 2 ≤
            ∫ x : V, k s x * gV.inner x (Y.val x) (Y.val x) ∂riemannianVolumeMeasure I V gV

omit [I.Boundaryless] in
private lemma change_multiplier (g : SmoothRiemannianMetric I M)
    (f p : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |p x| ≤ B) (he : f = p) :
    vectorL2Mul g f hf A hA ha = vectorL2Mul g p hp B hB hb := by
  subst p
  exact vectorL2Mul_bounds_independent g f hf A B hA hB ha hb

open private weighted_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSharpLocalQuotientMass

private lemma ambient_energy (g : SmoothRiemannianMetric I M) (k : C^∞⟮I, M; ℝ⟯)
    {U V : TopologicalSpace.Opens M} [SigmaCompactSpace U] [SigmaCompactSpace V]
    (hU : IsCompact (closure (U : Set M))) (hv : V ≤ U)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ x : U, |k (x : M)| ≤ A)
    (X : TensorL2 1 0 (g.restrictOpen U))
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := V))
    (he : (exists_unique_native_vector_open_extension g U).choose X =
      (exists_unique_native_vector_open_extension g V).choose
        (compactVectorToL2 (g.restrictOpen V) Y)) :
    let gV := g.restrictOpen V
    ⟪vectorL2Mul (g.restrictOpen U) (fun x : U => k (x : M))
      (k.contMDiff.comp contMDiff_subtype_val) A hA ha X, X⟫_ℝ =
      ∫ x : V, k x * gV.inner x (Y.val x) (Y.val x) ∂riemannianVolumeMeasure I V gV := by
  intro gV
  obtain ⟨η, hη, hcη, _, _, hnη⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      hU isOpen_univ (subset_univ _)
  let f := fun x => η x * k x
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hη.mul k.contMDiff
  have heq (x : M) (hx : x ∈ U) : f x = k x := by
    have h1 : η x = 1 :=
      ((eventually_nhdsSet_iff_forall.mp hnη) x (subset_closure hx)).self_of_nhds
    exact congrArg (· * k x) h1 |>.trans (one_mul _)
  have hc : HasCompactSupport f := hcη.mul_right
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuous hf.continuous
  let C := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  have hcf (x) : |f x| ≤ C := (hb x).trans (le_max_right _ _)
  have hmul := change_multiplier (g.restrictOpen U) (fun x : U => k x) (fun x : U => f x)
    (k.contMDiff.comp contMDiff_subtype_val) (hf.comp contMDiff_subtype_val)
    hA hC ha (fun x : U => hcf x) (funext fun x => (heq x x.property).symm)
  rw [hmul, ← weighted_extension g U f hf C hC hcf, he,
    weighted_extension g V f hf C hC hcf]
  refine (vectorL2Mul_pairing_core gV (fun x : V => f x) (hf.comp contMDiff_subtype_val)
    C hC (fun x : V => hcf x) Y Y).2.trans ?_
  apply integral_congr_ae
  filter_upwards [] with x
  rw [heq x (hv x.property)]

open private smooth_positive_sqrt weighted_mass_identity from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2
open private multiplier_metric from
  RicciFlow.Geometry.Flow.RicciFlow.NativeSharpLocalQuotientMass

omit [I.Boundaryless] in
private lemma sqrt_mass (q : SmoothRiemannianMetric I M) (k : M → ℝ)
    (h : ContMDiff I 𝓘(ℝ) ∞ k) (hp : ∀ x, 0 < k x)
    (hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (k x)))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x, |k x| ≤ A) (hb : ∀ x, |Real.sqrt (k x)| ≤ B)
    (v : TensorL2 1 0 q) :
    ‖vectorL2Mul q _ hs B hB hb v‖ ^ 2 = ⟪vectorL2Mul q k h A hA ha v, v⟫_ℝ := by
  have he := weighted_mass_identity q (fun x => Real.sqrt (k x)) (fun _ => 1) k
    hs contMDiff_const h B 1 A hB zero_le_one hA hb (fun _ => (abs_one.le)) ha
    (fun x => by rw [Real.mul_self_sqrt (hp x).le, one_mul, mul_one]) v
  rwa [vectorL2Mul_const, one_smul, ContinuousLinearMap.id_apply] at he

private lemma earlier_mass (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {U V : TopologicalSpace.Opens M} [SigmaCompactSpace U] [SigmaCompactSpace V]
    (hU : IsCompact (closure (U : Set M))) (hv : V ≤ U)
    {r s : ℝ} (hrs : r = s) {C : ℝ}
    (hr : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) ((g r).restrictOpen U) C)
    (hs : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) ((g s).restrictOpen U) C)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ x : U, |k r (x : M)| ≤ A)
    (f : TensorL2 1 0 (q.restrictOpen U))
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := V))
    (he : (exists_unique_native_vector_open_extension (g s) U).choose
        (vectorL2MetricEquiv _ _ hs f) =
      (exists_unique_native_vector_open_extension (g s) V).choose
        (compactVectorToL2 ((g s).restrictOpen V) Y)) :
    let G := vectorL2MetricEquiv _ _ hr
    let gV := (g s).restrictOpen V
    let W := vectorL2Mul (q.restrictOpen U) (fun x : U => k r (x : M))
      ((k r).contMDiff.comp contMDiff_subtype_val) A hA ha
    ⟪G (W f), G f⟫_ℝ =
      ∫ x : V, k s x * gV.inner x (Y.val x) (Y.val x) ∂riemannianVolumeMeasure I V gV := by
  subst r
  intro G gV W
  dsimp only [G, W]
  rw [multiplier_metric]
  exact ambient_energy (g s) (k s) hU hv hA ha _ Y he

private lemma terminal_mass (q : SmoothRiemannianMetric I M)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c r : ℝ} (hr : r = c) (hp : ∀ x, 0 < k c x)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (hs : ContMDiff I 𝓘(ℝ) ∞ (fun x : U => Real.sqrt (k c (x : M))))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ x : U, |k r (x : M)| ≤ A) (hb : ∀ x : U, |Real.sqrt (k c (x : M))| ≤ B)
    (v : TensorL2 1 0 (q.restrictOpen U)) :
    ‖(exists_unique_native_vector_open_extension q U).choose
      (vectorL2Mul (q.restrictOpen U) _ hs B hB hb v)‖ ^ 2 =
    ⟪vectorL2Mul (q.restrictOpen U) (fun x : U => k r (x : M))
      ((k r).contMDiff.comp contMDiff_subtype_val) A hA ha v, v⟫_ℝ := by
  subst r
  rw [LinearIsometry.norm_map]
  exact sqrt_mass _ (fun x : U => k c x) _ (fun x => hp x) hs hA hB ha hb _

/-- The original compact mass controls the terminal vector in the ambient Hilbert space. -/
theorem native_forward_sharp_budget (S : SolutionOn (I := I) (M := M) D)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T) (hp : ∀ x, 0 < k c x)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hU : IsCompact (closure (U : Set M)))
    (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (h : nativeForwardSharpContractionContract S k hT U F) :
    nativeForwardSharpBudgetContract S k hT U F := by
  unfold nativeForwardSharpBudgetContract
  intro q φ J
  have hs := smooth_positive_sqrt (k c) hp
  obtain ⟨R, hR⟩ := hU.exists_bound_of_continuousOn hs.continuous.continuousOn
  let B := max 0 R
  have hB : 0 ≤ B := le_max_left _ _
  have ha (x : U) : |φ x| ≤ B :=
    (show |φ x| ≤ R from hR _ (subset_closure x.property)).trans (le_max_right _ _)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hs.comp contMDiff_subtype_val
  refine ⟨B, hB, hφ, ha, ?_⟩
  intro W s ht g G EU hb0 hbT z d V iV hv gV EV Y u hu he
  obtain ⟨A, hA, hak, hbound⟩ := h
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let t : Icc (0 : ℝ) T := ⟨c - s, hb0.le, hbT⟩
  have hz := terminal_mass q k (sub_zero c) hp U hφ hA hB (hak t₀) ha (u z)
  have hd := earlier_mass q S.family.metric k hU hv (sub_sub_cancel c s)
    (F.metricBound (c - t.val) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩)
    (F.metricBound s (Ioo_subset_Icc_self ht)) hA (hak t) (u d) Y he
  exact hz.le.trans ((hbound hb0 hbT u hu).trans_eq hd)

end DifferentialGeometry.PDE.RicciFlow
end
