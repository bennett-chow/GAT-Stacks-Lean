/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeOpenWeightTimeActions
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import RicciFlow.Geometry.Flow.RicciFlow.VectorMovingWeight
import RicciFlow.Geometry.Flow.RicciFlow.VectorH1Evolution
import RicciFlow.Analysis.Parabolic.TimeSobolev.WeakMovingMassEnergy

/-! # Weighted energy for a specified native vector evolution -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
private local instance completeModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance manifoldOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

private local instance manifoldTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma slice_smooth {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M)))
    {t : ℝ} (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => f (t, x)) := by
  intro x
  exact ((hf (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)

private def bundleWeight {J : Set ℝ} (hJ : IsOpen J) (f : ℝ × M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M)))
    (t : ℝ) : C^∞⟮I, M; ℝ⟯ := by
  classical
  exact if ht : t ∈ J then ⟨fun x => f (t, x), slice_smooth hJ hf ht⟩ else 0

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma bundleWeight_eq {J : Set ℝ} (hJ : IsOpen J) (f : ℝ × M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M)))
    {t : ℝ} (ht : t ∈ J) (x : M) : bundleWeight hJ f hf t x = f (t, x) := by
  classical
  simp [bundleWeight, ht]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] in
private lemma time_derivative_smooth {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun r => f (r, p.2)) p.1) (J ×ˢ (univ : Set M)) := by
  intro p hp
  exact (timeDeriv_smoothAt
    ((hf p hp).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp)) (by simp)).contMDiffWithinAt

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma scalar_derivative {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M)))
    {t : ℝ} (ht : t ∈ J) (x : M) :
    HasDerivAt (fun r => f (r, x)) (deriv (fun r => f (r, x)) t) t := by
  have hh := ((hf (t, x) ⟨ht, mem_univ x⟩).contMDiffAt
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
      (contMDiffAt_id.prodMk (contMDiffAt_const (c := x)))
  exact (contMDiffAt_iff_contDiffAt.mp hh).differentiableAt (by simp) |>.hasDerivAt

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma reversed_derivative {J : Set ℝ} (hJ : IsOpen J) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ (univ : Set M)))
    {c t : ℝ} (ht : c - t ∈ J) (x : M) :
    deriv (fun r => f (c - r, x)) t = -deriv (fun r => f (r, x)) (c - t) := by
  simpa only [Function.comp_def, zero_sub, neg_smul, one_smul] using
    ((scalar_derivative hJ hf ht x).scomp t
      ((hasDerivAt_const t c).sub (hasDerivAt_id t))).deriv

omit [I.Boundaryless] in
private lemma multiplier_congr (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |h x| ≤ A) (he : f = h) :
    vectorL2Mul g f hf A hA ha = vectorL2Mul g h hh A hA hb := by
  subst h
  rfl

omit [I.Boundaryless] in
private lemma multiplier_neg (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |h x| ≤ A)
    (he : ∀ x, h x = -f x) :
    vectorL2Mul g h hh A hA hb = -vectorL2Mul g f hf A hA ha := by
  have hr : ∀ x, |(-1 : ℝ) * f x| ≤ |(-1 : ℝ)| * A := by simpa using ha
  have hs := vectorL2Mul_smul g f hf A hA (-1) ha hr
  simp only [abs_neg, abs_one, one_mul, neg_smul, one_smul] at hs
  refine (multiplier_congr g h (fun x => -1 * f x) hh (contMDiff_const.mul hf)
    A hA hb (by simpa using hr) (funext fun x => by simpa using he x)).trans ?_
  exact hs

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
private lemma weight_packet {J : Set ℝ} (hJ : IsOpen J) (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (J ×ˢ (univ : Set M))) :
    ∃ Φ Θ : ℝ → C^∞⟮I, M; ℝ⟯,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => Φ p.1 p.2) (J ×ˢ (univ : Set M)) ∧
      ContinuousOn (fun p : ℝ × M => Θ p.1 p.2) (J ×ˢ (univ : Set M)) ∧
      (∀ t ∈ J, ∀ x, HasDerivAt (fun r => Φ r x) (Θ t x) t) ∧
      (∀ t ∈ J, ∀ x, Φ t x = φ (t, x)) ∧
      ∀ t ∈ J, ∀ x, Θ t x = deriv (fun r => φ (r, x)) t := by
  let θ := fun p : ℝ × M => deriv (fun r => φ (r, p.2)) p.1
  have hθ := time_derivative_smooth hJ hφ
  let Φ := bundleWeight hJ φ hφ
  let Θ := bundleWeight hJ θ hθ
  have hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (J ×ˢ (univ : Set M)) :=
    hφ.congr (fun p hp => bundleWeight_eq hJ φ hφ hp.1 p.2)
  have hΘ : ContinuousOn (fun p : ℝ × M => Θ p.1 p.2) (J ×ˢ (univ : Set M)) :=
    hθ.continuousOn.congr (fun p hp => bundleWeight_eq hJ θ hθ hp.1 p.2)
  refine ⟨Φ, Θ, hΦ, hΘ, ?_, fun t ht x => bundleWeight_eq hJ φ hφ ht x,
    fun t ht x => bundleWeight_eq hJ θ hθ ht x⟩
  intro t ht x
  rw [show Θ t x = θ (t, x) from bundleWeight_eq hJ θ hθ ht x]
  apply (scalar_derivative hJ hφ ht x).congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds ht] with r hr
  exact bundleWeight_eq hJ φ hφ hr x

private lemma bundled_weight_variation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (φ θ : ℝ → C^∞⟮I, M; ℝ⟯)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M => φ p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hθ : ContinuousOn (fun p : ℝ × M => θ p.1 p.2)
      (D.regular ×ˢ (univ : Set M)))
    (hderiv : ∀ t ∈ D.regular, ∀ x, HasDerivAt (fun r => φ r x) (θ t x) t)
    {c T C KR KS A B : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (ha : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (c - t) x| ≤ A)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |θ (c - t) x| ≤ B) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let W := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (φ (c - t)) (φ (c - t)).contMDiff A hA (ha t t.property)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (θ (c - t)) (θ (c - t)).contMDiff B hB (hd t t.property)
    let J := fun t => (J₀ t).comp (W t)
    let R := fun t => (R₀ t).comp (W t) - (J₀ t).comp (V t)
    Continuous J ∧ (∀ u v, Continuous (fun t => R t u v)) ∧
    (∀ t u v, J t u v = J t v u) ∧
    (∀ (u v : TensorL2 1 0 q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (pt r) u v) (R ⟨t, ht⟩ u v) (Icc 0 T) t) ∧
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, ‖R t‖ ≤ N := by
  intro q g pt J₀ R₀ W V J R
  have hh := reversed_vectorL2WeightedMass_variation S hS φ θ hφ hθ hderiv
    hT hKR hKS hA hB hreg hb hR hSc ha hd
  have hj : Continuous J := hh.1
  have hr : Continuous (fun p : Icc (0 : ℝ) T × (TensorL2 1 0 q × TensorL2 1 0 q) =>
      R p.1 p.2.1 p.2.2) := hh.2.1
  have hs : ∀ t u v, J t u v = J t v u := hh.2.2.1
  have hd' : ∀ (u v : TensorL2 1 0 q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (pt r) u v) (R ⟨t, ht⟩ u v) (Icc 0 T) t :=
    hh.2.2.2.2.2.1
  have hn : ∃ N : ℝ, 0 ≤ N ∧ ∀ t, ‖R t‖ ≤ N := by
    obtain ⟨N, hN, hNb, _⟩ := hh.2.2.2.2.2.2
    exact ⟨N, zero_le_one.trans hN, fun t => (hNb t).2⟩
  refine ⟨hj, ?_, hs, hd', hn⟩
  intro u v
  change Continuous ((fun p : Icc (0 : ℝ) T × (TensorL2 1 0 q × TensorL2 1 0 q) =>
    R p.1 p.2.1 p.2.2) ∘ (fun t => (t, (u, v))))
  apply hr.comp
  exact continuous_id.prodMk continuous_const

private lemma reverse_weight_variation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (D.regular ×ˢ (univ : Set M)))
    {c T C KR KS A B : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => φ (c - t, x)))
    (hd : ∀ t : Icc (0 : ℝ) T,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => deriv (fun r => φ (c - r, x)) t))
    (ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |φ (c - t, x)| ≤ A)
    (hda : ∀ t : Icc (0 : ℝ) T, ∀ x, |deriv (fun r => φ (c - r, x)) t| ≤ B) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt := projIcc 0 T hT.le
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let L := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => φ (c - t, x)) (hs t) A hA (ha t)
    let Ld := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => deriv (fun r => φ (c - r, x)) t) (hd t) B hB (hda t)
    let J := fun t => (J₀ t).comp (L t)
    let R := fun t => (R₀ t).comp (L t) + (J₀ t).comp (Ld t)
    Continuous J ∧ (∀ u v, Continuous (fun t => R t u v)) ∧
    (∀ t u v, J t u v = J t v u) ∧
    (∀ (u v : TensorL2 1 0 q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (pt r) u v) (R ⟨t, ht⟩ u v) (Icc 0 T) t) ∧
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, ‖R t‖ ≤ N := by
  intro q g pt J₀ R₀ L Ld J R
  obtain ⟨Φ, Θ, hΦ, hΘ, hderiv, heΦ, heΘ⟩ := weight_packet D.regular_isOpen φ hφ
  have hΦb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : M) : |Φ (c - t) x| ≤ A := by
    rw [show Φ (c - t) x = φ (c - t, x) from
      heΦ (c - t) (hreg t ht) x]
    exact ha ⟨t, ht⟩ x
  have hΘb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (x : M) : |Θ (c - t) x| ≤ B := by
    have he := hda ⟨t, ht⟩ x
    rw [reversed_derivative D.regular_isOpen hφ (hreg t ht) x, abs_neg] at he
    rw [show Θ (c - t) x = deriv (fun r => φ (r, x)) (c - t) from
      heΘ (c - t) (hreg t ht) x]
    exact he
  let L₁ := fun t : Icc (0 : ℝ) T =>
    vectorL2Mul q (Φ (c - t)) (Φ (c - t)).contMDiff A hA (hΦb t t.property)
  let L₂ := fun t : Icc (0 : ℝ) T =>
    vectorL2Mul q (Θ (c - t)) (Θ (c - t)).contMDiff B hB (hΘb t t.property)
  have heL (t : Icc (0 : ℝ) T) : L₁ t = L t :=
    multiplier_congr q _ _ _ _ A hA _ _
      (funext fun x => heΦ (c - t) (hreg t t.property) x)
  have heLd (t : Icc (0 : ℝ) T) : Ld t = -L₂ t := by
    apply multiplier_neg q _ _ _ _ B hB _ _
    intro x
    rw [show Θ (c - t) x = deriv (fun r => φ (r, x)) (c - t) from
      heΘ (c - t) (hreg t t.property) x]
    exact reversed_derivative D.regular_isOpen hφ (hreg t t.property) x
  have heJ : (fun t => (J₀ t).comp (L₁ t)) = J := by
    funext t
    rw [heL]
  have heR : (fun t => (R₀ t).comp (L₁ t) - (J₀ t).comp (L₂ t)) = R := by
    funext t
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change R₀ t (L₁ t u) v - J₀ t (L₂ t u) v = R₀ t (L t u) v + J₀ t (Ld t u) v
    rw [heL, heLd]
    simp only [neg_apply, map_neg, sub_eq_add_neg]
  have hh := bundled_weight_variation S hS Φ Θ (hΦ.of_le (by simp)) hΘ hderiv
    hT hKR hKS hA hB hreg hb hR hSc hΦb hΘb
  change Continuous (fun t => (J₀ t).comp (L₁ t)) ∧ _ at hh
  rw [heJ, heR] at hh
  exact hh

private lemma continuous_trajectory_energy
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ a b, Continuous (fun t => R t a b))
    {N : ℝ} (hN : 0 ≤ N) (hRb : ∀ t, ‖R t‖ ≤ N)
    (hsym : ∀ t x y, J t x y = J t y x)
    (hd : ∀ (a b : L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) a b)
        (R ⟨t, ht⟩ a b) (Icc 0 T) t)
    (v : C(Icc (0 : ℝ) T, L)) (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i))
    (hv : (fun t => v (projIcc 0 T hT.le t)) =ᵐ[timeMeasure T] (fun t => i (U t)))
    (F : ℝ → ℝ)
    (hF : (fun t => 2 * p.deriv t (U t) -
      R (projIcc 0 T hT.le t) (i (U t)) (i (U t))) =ᵐ[timeMeasure T] F) :
    let E := fun t => J (projIcc 0 T hT.le t)
      (v (projIcc 0 T hT.le t)) (v (projIcc 0 T hT.le t))
    AbsolutelyContinuousOnInterval E 0 T ∧ ContinuousOn E (Icc 0 T) ∧
    Integrable F (timeMeasure T) ∧
    (∀ᵐ t ∂timeMeasure T, HasDerivAt E (F t) t) ∧
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      E t - E s = ∫ r in s..t, F r := by
  intro E
  obtain ⟨_, hri, e, hea, hec, _, hed, heftc, _, huniq⟩ :=
    exists_weak_moving_mass_energy hT i J R hJ hR hN hRb hsym hd U p hp
  have hEc : ContinuousOn E (Icc 0 T) :=
    ((hJ.clm_apply v.continuous).clm_apply v.continuous).comp
      continuous_projIcc |>.continuousOn
  have hEa : E =ᵐ[timeMeasure T]
      (fun t => J (projIcc 0 T hT.le t) (i (U t)) (i (U t))) := by
    filter_upwards [hv] with t ht
    change J _ (v _) (v _) = _
    rw [ht]
  have heq := huniq E hEc hEa
  have hio : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0 : ℝ) T := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact self_mem_ae_restrict measurableSet_Ioo
  refine ⟨hea.congr ?_, hEc, hri.congr hF, ?_, ?_⟩
  · simpa only [uIcc_of_le hT.le] using heq.symm
  · filter_upwards [hed, hF, hio] with t ht hft hit
    rw [hft] at ht
    apply ht.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hit.1 hit.2] with r hr
    exact heq hr
  · intro s hs t ht
    rw [heq ht, heq hs, heftc s hs t ht]
    apply intervalIntegral.integral_congr_ae
    have hfa := (ae_restrict_iff' measurableSet_Icc).mp hF
    filter_upwards [hfa] with r hr hrt
    exact hr ((uIcc_subset_Icc hs ht) (uIoc_subset_uIcc hrt))

private lemma weighted_mass_dual
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L)
    (J₀ : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (Lw : Icc (0 : ℝ) T → L →L[ℝ] L)
    (W V : Icc (0 : ℝ) T → X →L[ℝ] X)
    (m f : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hsym : ∀ t x y, J₀ t x y = J₀ t y x)
    (hwsym : ∀ t x y, J₀ t (Lw t x) y = J₀ t (Lw t y) x)
    (hW : ∀ t z, i (W t z) = Lw t (i z))
    (TD : timeH1 (X →L[ℝ] ℝ) T →L[ℝ] timeH1 (X →L[ℝ] ℝ) T)
    (hTD : ∀ p, (∀ t (ht : t ∈ Icc (0 : ℝ) T),
        (TD p).toFun t = (p.toFun t).comp (W ⟨t, ht⟩)) ∧
      (TD p).deriv =ᵐ[timeMeasure T]
        (fun t => (p.toFun t).comp (V (projIcc 0 T hT.le t)) +
          (p.deriv t).comp (W (projIcc 0 T hT.le t))))
    (v : C(Icc (0 : ℝ) T, L)) (U : timeL2 X T)
    (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] (fun t => m (projIcc 0 T hT.le t) (U t)))
    (hd : p.deriv =ᵐ[timeMeasure T] (fun t => f (projIcc 0 T hT.le t) (U t)))
    (hpair : ∀ t z, J₀ t (v t) (i z) = p.toFun t z) :
    (∀ (t : Icc (0 : ℝ) T) z, (TD p).toFun t z = J₀ t (Lw t (v t)) (i z)) ∧
    (TD p).deriv =ᵐ[timeMeasure T]
      (fun t => (m (projIcc 0 T hT.le t) (U t)).comp (V (projIcc 0 T hT.le t)) +
        (f (projIcc 0 T hT.le t) (U t)).comp (W (projIcc 0 T hT.le t))) := by
  refine ⟨?_, ?_⟩
  · intro t z
    rw [(hTD p).1 t t.property]
    change p.toFun t (W t z) = _
    rw [← hpair, hW, hsym t (v t), hwsym]
  · filter_upwards [(hTD p).2, hp, hd] with t hdt hpt hft
    rw [hdt, hpt, hft]

private lemma prescribed_energy_of_dual_action {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (D.regular ×ˢ (univ : Set M)))
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let pt := projIcc 0 T hT.le
    let i := TensorH1ComplToTensorL2 q 1 0
    let ψ := fun p : ℝ × M => φ (c - p.1, p.2)
    let δ := fun p : ℝ × M => deriv (fun r => ψ (r, p.2)) p.1
    ∀ A₁ B₁ C₁ D₁ : ℝ, ∀ hA₁ : 0 ≤ A₁, ∀ hB₁ : 0 ≤ B₁,
    ∀ hC₁ : 0 ≤ C₁, ∀ hD₁ : 0 ≤ D₁,
    ∀ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (t, x)),
    ∀ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => δ (t, x)),
    ∀ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |ψ (t, x)| ≤ A₁,
    ∀ hb₁ : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => ψ (t, y)) x)
        (gradFun q (fun y => ψ (t, y)) x)) ≤ B₁,
    ∀ hc : ∀ t : Icc (0 : ℝ) T, ∀ x, |δ (t, x)| ≤ C₁,
    ∀ hdg : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => δ (t, y)) x)
        (gradFun q (fun y => δ (t, y)) x)) ≤ D₁,
    let W := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => ψ (t, x)) (hs t) A₁ B₁ hA₁ hB₁ (ha t) (hb₁ t)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => δ (t, x)) (hd t) C₁ D₁ hC₁ hD₁ (hc t) (hdg t)
    let L := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => ψ (t, x)) (hs t) A₁ hA₁ (ha t)
    let Ld := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => δ (t, x)) (hd t) C₁ hC₁ (hc t)
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let J := fun t => (J₀ t).comp (L t)
    let R := fun t => (R₀ t).comp (L t) + (J₀ t).comp (Ld t)
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    ∀ TD : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T →L[ℝ]
      timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
    (∀ p, (TD p).initial = p.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) T),
        (TD p).toFun t = (p.toFun t).comp (W ⟨t, ht⟩)) ∧
      (TD p).deriv =ᵐ[timeMeasure T]
        (fun t => (p.toFun t).comp (V (pt t)) + (p.deriv t).comp (W (pt t)))) →
    ∀ (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Y : timeL2 (TensorH1Compl q 1 0) T)
      (p₀ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p₀.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (Y t)) →
      (p₀.deriv =ᵐ[timeMeasure T] fun t => f (pt t) (Y t)) →
      ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (Y t)) →
      (∀ t a, J₀ t (v t) (i a) = p₀.toFun t a) →
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.initial = p₀.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t (v t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
            (f (pt t) (Y t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) (v (pt t)) (v (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Y t) (V (pt t) (Y t)) +
            f (pt t) (Y t) (W (pt t) (Y t))) -
          R (pt t) (i (Y t)) (i (Y t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
          (v ⟨0, le_rfl, hT.le⟩) ∧
        Integrable Rate (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T, HasDerivAt Energy (Rate t) t) ∧
        ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
          Energy t - Energy s = ∫ r in s..t, Rate r := by
  intro q g pt i ψ δ A₁ B₁ C₁ D₁ hA₁ hB₁ hC₁ hD₁ hs hd ha hb₁ hc hdg
    W V L Ld J₀ R₀ J R m f TD hTD
  obtain ⟨hJ, hRc, hJs, hJd, Nr, hNr, hRb⟩ :=
    reverse_weight_variation S hS φ hφ hT hKR hKS hA₁ hC₁ hreg hb hR hSc hs hd ha hc
  obtain ⟨_, _, hJ₀⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  have hJ₀s (t : Icc (0 : ℝ) T) (a b : TensorL2 1 0 q) : J₀ t a b = J₀ t b a :=
    (hJ₀ t a b).2.2.2.1
  have hW (t : Icc (0 : ℝ) T) (z : TensorH1Compl q 1 0) : i (W t z) = L t (i z) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 q _ (hs t) A₁ B₁ hA₁ hB₁ (ha t) (hb₁ t)) z
  intro v Y p₀ hp₀ hd₀ hva hvp
  let p := TD p₀
  have hw := weighted_mass_dual hT i J₀ L W V m f hJ₀s hJs hW TD
    (fun z => (hTD z).2) v Y p₀ hp₀ hd₀ hvp
  have hwp : ∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t (v t) (i z) := hw.1
  have hdp : p.deriv =ᵐ[timeMeasure T]
      (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
        (f (pt t) (Y t)).comp (W (pt t))) := hw.2
  refine ⟨p, (hTD p₀).1, hwp, hdp, ?_⟩
  intro Energy Rate
  have hpa : p.toFun =ᵐ[timeMeasure T] (fun t => (J (pt t) (i (Y t))).comp i) := by
    filter_upwards [hva, self_mem_ae_restrict measurableSet_Icc] with t ht hit
    apply ContinuousLinearMap.ext
    intro z
    have he := hwp (pt t) z
    have hept : (pt t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hT.le hit)
    rw [hept, ht] at he
    exact he
  have hRate : (fun t => 2 * p.deriv t (Y t) -
      R (pt t) (i (Y t)) (i (Y t))) =ᵐ[timeMeasure T] Rate := by
    filter_upwards [hdp] with t ht
    rw [ht]
    rfl
  obtain ⟨hea, hec, hri, hed, heftc⟩ := continuous_trajectory_energy hT i J R hJ hRc
    hNr hRb hJs hJd v Y p hpa hva Rate hRate
  refine ⟨hea, hec, ?_, hri, hed, heftc⟩
  change J (pt 0) (v (pt 0)) (v (pt 0)) = _
  rw [show pt 0 = ⟨0, le_rfl, hT.le⟩ from projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩]

omit [SigmaCompactSpace M] in
/-- Weighted energy for the given native trajectory, preserving its PDE witness. -/
theorem native_open_prescribed_vector_energy {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φ (D.regular ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] (hUK : (U : Set M) ⊆ K)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set U) ((S.family.metric c).restrictOpen U)
        ((S.family.metric (c - t)).restrictOpen U) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound ((S.family.metric c).restrictOpen U)
        ((S.family.metric (c - t)).restrictOpen U) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : U) (v : TangentSpace I x),
      |ricciTensor ((S.family.metric (c - t)).restrictOpen U) x v v| ≤
        KR * ((S.family.metric (c - t)).restrictOpen U).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |metricScalarAt ((S.family.metric (c - t)).restrictOpen U) x| ≤ KS) :
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let pt := projIcc 0 T hT.le
    let i := TensorH1ComplToTensorL2 q 1 0
    let ψ := fun p : ℝ × U => φ (c - p.1, (p.2 : M))
    let δ := fun p : ℝ × U => deriv (fun r => ψ (r, p.2)) p.1
    ∃ A₁ B₁ C₁ D₁ : ℝ, ∃ hA₁ : 0 ≤ A₁, ∃ hB₁ : 0 ≤ B₁,
    ∃ hC₁ : 0 ≤ C₁, ∃ hD₁ : 0 ≤ D₁,
    ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ψ (t, x)),
    ∃ hd : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => δ (t, x)),
    ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |ψ (t, x)| ≤ A₁,
    ∃ hb₁ : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => ψ (t, y)) x)
        (gradFun q (fun y => ψ (t, y)) x)) ≤ B₁,
    ∃ hc : ∀ t : Icc (0 : ℝ) T, ∀ x, |δ (t, x)| ≤ C₁,
    ∃ hdg : ∀ t : Icc (0 : ℝ) T, ∀ x,
      Real.sqrt (q.inner x (gradFun q (fun y => δ (t, y)) x)
        (gradFun q (fun y => δ (t, y)) x)) ≤ D₁,
    let W := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => ψ (t, x)) (hs t) A₁ B₁ hA₁ hB₁ (ha t) (hb₁ t)
    let V := fun t : Icc (0 : ℝ) T =>
      vectorH1Mul q (fun x => δ (t, x)) (hd t) C₁ D₁ hC₁ hD₁ (hc t) (hdg t)
    let L := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => ψ (t, x)) (hs t) A₁ hA₁ (ha t)
    let Ld := fun t : Icc (0 : ℝ) T =>
      vectorL2Mul q (fun x => δ (t, x)) (hd t) C₁ hC₁ (hc t)
    let J₀ := vectorL2FamilyMass q g hb
    let R₀ := vectorL2FamilyMassRate q g hb hR hSc
    let J := fun t => (J₀ t).comp (L t)
    let R := fun t => (R₀ t).comp (L t) + (J₀ t).comp (Ld t)
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    ∀ (v : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Y : timeL2 (TensorH1Compl q 1 0) T)
      (p₀ : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T),
      (p₀.toFun =ᵐ[timeMeasure T] fun t => m (pt t) (Y t)) →
      (p₀.deriv =ᵐ[timeMeasure T] fun t => f (pt t) (Y t)) →
      ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => i (Y t)) →
      (∀ t a, J₀ t (v t) (i a) = p₀.toFun t a) →
    ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
      p.initial = p₀.initial.comp (W ⟨0, le_rfl, hT.le⟩) ∧
        (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z = J t (v t) (i z)) ∧
        p.deriv =ᵐ[timeMeasure T]
          (fun t => (m (pt t) (Y t)).comp (V (pt t)) +
            (f (pt t) (Y t)).comp (W (pt t))) ∧
        let Energy := fun t => J (pt t) (v (pt t)) (v (pt t))
        let Rate := fun t =>
          2 * (m (pt t) (Y t) (V (pt t) (Y t)) +
            f (pt t) (Y t) (W (pt t) (Y t))) -
          R (pt t) (i (Y t)) (i (Y t))
        AbsolutelyContinuousOnInterval Energy 0 T ∧ ContinuousOn Energy (Icc 0 T) ∧
        Energy 0 = J ⟨0, le_rfl, hT.le⟩ (v ⟨0, le_rfl, hT.le⟩)
          (v ⟨0, le_rfl, hT.le⟩) ∧
        Integrable Rate (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T, HasDerivAt Energy (Rate t) t) ∧
        ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
          Energy t - Energy s = ∫ r in s..t, Rate r := by
  intro q g pt i ψ δ
  let SU := solutionOnRestrictOpen S U
  have hSU : IsSolutionOn SU := isSolutionOn_restrictOpen S hS U
  let φU := fun p : ℝ × U => φ (p.1, (p.2 : M))
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × U => (p.1, (p.2 : M))) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have hφU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ φU
      (D.regular ×ˢ (univ : Set U)) :=
    hφ.comp hi.contMDiffOn (fun _ hp => ⟨hp.1, trivial⟩)
  let Jr := {t : ℝ | c - t ∈ D.regular}
  have hJr : IsOpen Jr := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => φ (c - p.1, p.2)) (Jr ×ˢ (univ : Set M)) :=
    hφ.comp hmap.contMDiffOn (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  obtain ⟨A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁, hs, hd, ha, hb₁, hc, hdg,
    _, _, _, _, _, _, _, _, TD, _, hTD⟩ :=
    exists_native_open_weight_time_actions (S.family.metric c) hJr hψ hK U hUK hT
      (fun t ht => hreg t ht)
  refine ⟨A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁, hs, hd, ha, hb₁, hc, hdg, ?_⟩
  exact prescribed_energy_of_dual_action SU hSU φU hφU hT hKR hKS hreg hb hA hR hSc
    A₁ B₁ C₁ D₁ hA₁ hB₁ hC₁ hD₁ hs hd ha hb₁ hc hdg TD hTD

end DifferentialGeometry.PDE.RicciFlow
