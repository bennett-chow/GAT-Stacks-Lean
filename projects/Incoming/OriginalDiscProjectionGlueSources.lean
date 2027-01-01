/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectionGlue
import OriginalDiscProjectionAtSources

/-! # Global disc projections with one smooth normalizer -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- One finite family before time and divisor choices.
Use the same smooth normalizer for every projection in a chart. -/
def nativeDiscGlobalProjectionsContract : Prop :=
  ∀ {X E ι : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (W : X → E → ι → ℂ) (k : X → ι),
    nativeDiscImmersionAtlas T U W k →
    ∃ (J : Finset X) (A : J → (ι → ℂ) →L[ℂ] E)
      (d : J → X → ℝ) (y : J → X → E) (M : X → E → ℝ),
      (∀ x, ∑ i, d i x = 1) ∧ (∀ x, ∃ i, 0 < d i x) ∧
      ∀ i, Continuous (d i) ∧ (∀ x, d i x ∈ Icc (0 : ℝ) 1) ∧
        nativeDiscProjectionChart T U (d i) (y i) M
          (fun p z => W p z (k i)) (fun p => A i ∘ W p)

variable {E ι X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype ι] [TopologicalSpace X]

private theorem projection_transport {J : Type*} [Fintype J]
    (s t : J → E → ℂ) (b c : J → E → E) (a : E → ℂ) (ψ : E → E) (x y : E)
    (ha : DifferentiableAt ℂ a x) (hψ : DifferentiableAt ℂ ψ x)
    (hn : a x ≠ 0) (hd : (fderiv ℂ ψ x).det ≠ 0) (he : ψ x = y)
    (ht : ∀ j, AnalyticAt ℂ (t j) y) (hc : ∀ j, AnalyticAt ℂ (c j) y)
    (hs : ∀ j, s j =ᶠ[𝓝 x] a • (t j ∘ ψ))
    (hb : ∀ j, b j =ᶠ[𝓝 x] a • (c j ∘ ψ))
    (ho : ∃ j, 0 < nativeDiscProjectionMass (t j) (c j) y) :
    let F := fun j => nativeDiscProjectionMass (s j) (b j) x
    let G := fun j => nativeDiscProjectionMass (t j) (c j) y
    0 < ∑ j, F j ∧ ∀ j, G j / (∑ i, G i) = F j / (∑ i, F i) ∧
      (0 < G j / (∑ i, G i) → s j x • ((t j y)⁻¹ • c j y) = b j x) := by
  subst y
  intro F G
  obtain ⟨hf, hg, eq⟩ := native_disc_projection_share s t b c a ψ x ha hψ hn hd
    (fun i => (ht i).differentiableAt) (fun i => (hc i).differentiableAt) hs hb ho
  refine ⟨hf, fun j => ⟨(eq j).1.symm, fun h => ?_⟩⟩
  have hp : 0 < G j := by
    simpa only [zero_mul] using (lt_div_iff₀ hg).mp h
  have h₁ : s j x = a x * t j (ψ x) := (hs j).eq_of_nhds
  have h₂ : b j x = a x • c j (ψ x) := (hb j).eq_of_nhds
  rw [h₁, h₂]
  exact (native_disc_projection_glue _ _ _ (ht j) (hc j)).2 hp (a x)

omit [FiniteDimensional ℂ E] in
private theorem projection_continuous (T : X → OpenPartialHomeomorph X E)
    (U : X → Set E) (d : X → ℝ)
    (h : ∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ T p p ∈ U p ∧
      ContDiffOn ℝ ∞ (d ∘ (T p).symm) (U p)) : Continuous d := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨hx, ho, hu, hd⟩ := h x
  have he := (hd.continuousOn.continuousAt (ho.mem_nhds hu)).comp
    ((T x).continuousAt hx)
  apply he.congr
  filter_upwards [(T x).open_source.mem_nhds hx] with y hy
  exact congrArg d ((T x).left_inv hy)

private theorem projection_formulas {J : Type*} [Fintype J]
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E) (W : X → E → ι → ℂ)
    (k : X → ι) (h : nativeDiscImmersionAtlas T U W k)
    (j : J → ι) (A : J → (ι → ℂ) →L[ℂ] E)
    (hJ : ∀ x, ∃ i, 0 < nativeDiscProjectionMass (fun z => W x z (j i)) (A i ∘ W x) (T x x)) :
    let s := fun p i z => W p z (j i)
    let b := fun p i => A i ∘ W p
    let F := fun p i => nativeDiscProjectionMass (s p i) (b p i)
    let M := fun p z => ∑ i, F p i z
    let d := fun i x => F x i (T x x) / M x (T x x)
    let y := fun i x => (s x i (T x x))⁻¹ • b x i (T x x)
    ∀ p, ∀ z ∈ U p, 0 < M p z ∧ ∀ i, d i ((T p).symm z) = F p i z / M p z ∧
      (0 < d i ((T p).symm z) → s p i z • y i ((T p).symm z) = b p i z) := by
  intro s b F M d y p z hz
  have ht := (h p).2.2.1 hz
  let x := (T p).symm z
  have hx : x ∈ (T p).source := (T p).map_target ht
  have hxz : T p x = z := (T p).right_inv ht
  obtain ⟨a, ψ, ha, hψ, hn, hd, he, hf⟩ :=
    (h p).2.2.2.2.2.2.2 x hx (hxz.symm ▸ hz)
  rw [hxz] at ha hψ hn hd he hf
  have hw := (h x).2.2.2.2.1 _ (h x).2.2.2.1
  refine projection_transport (s p) (s x) (b p) (b x) a ψ z (T x x) ha hψ hn hd he
    (fun i => ?_) (fun i => ((A i).analyticAt _).comp hw) (fun i => ?_) (fun i => ?_) (hJ x)
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) (j i)).analyticAt _).comp hw
  · exact hf.mono fun w hw' => congrFun hw' (j i)
  · filter_upwards [hf] with w hw'
    change A i (W p w) = a w • A i (W x (ψ w))
    rw [hw']
    exact map_smul (A i) (a w) (W x (ψ w))

/-- Center values define the global functions. The overlap
calculation identifies them with the local formulas, including
all of the zero weights. -/
theorem native_disc_global_projections : nativeDiscGlobalProjectionsContract := by
  intro X E ι _ _ _ _ _ _ T U W k h
  obtain ⟨A, J, hJ⟩ := native_disc_projection_cover T U W k h
  let a := fun i : J => A i
  let j := fun i : J => k i
  let s := fun p i z => W p z (j i)
  let b := fun p i => a i ∘ W p
  let F := fun p i => nativeDiscProjectionMass (s p i) (b p i)
  let M := fun p z => ∑ i, F p i z
  let d := fun i x => F x i (T x x) / M x (T x x)
  let y := fun i x => (s x i (T x x))⁻¹ • b x i (T x x)
  have hr (x) : ∃ i, 0 < F x i (T x x) := by
    obtain ⟨p, hp, hp'⟩ := hJ x
    exact ⟨⟨p, hp⟩, hp'⟩
  have he := projection_formulas T U W k h j a hr
  have hp (p z) (hz : z ∈ U p) : 0 < M p z := (he p z hz).1
  have hm (x) : 0 < M x (T x x) := hp x _ (h x).2.2.2.1
  have hs (p i) : AnalyticOnNhd ℂ (s p i) (U p) := by
    let π := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) (j i)
    exact fun z hz => (π.analyticAt _).comp ((h p).2.2.2.2.1 z hz)
  have hb (p i) : AnalyticOnNhd ℂ (b p i) (U p) :=
    fun z hz => ((a i).analyticAt _).comp ((h p).2.2.2.2.1 z hz)
  have hf (p i z) (hz : z ∈ U p) : ContDiffAt ℝ ∞ (F p i) z :=
    (native_disc_projection_glue _ _ z (hs p i z hz) (hb p i z hz)).1
  have hM (p) : ContDiffOn ℝ ∞ (M p) (U p) :=
    fun z hz => (ContDiffAt.sum fun i _ => hf p i z hz).contDiffWithinAt
  have hd (i p) : ContDiffOn ℝ ∞ (d i ∘ (T p).symm) (U p) := by
    have ht : ContDiffOn ℝ ∞ (F p i) (U p) := fun z hz => (hf p i z hz).contDiffWithinAt
    exact (ht.div (hM p) (fun z hz => (hp p z hz).ne')).congr
      (fun z hz => ((he p z hz).2 i).1)
  refine ⟨J, a, d, y, M, fun x => ?_, fun x => ?_, fun i => ⟨?_, fun x => ?_, fun p => ?_⟩⟩
  · unfold d
    rw [← Finset.sum_div]
    exact div_self (hm x).ne'
  · obtain ⟨i, hi⟩ := hr x
    exact ⟨i, div_pos hi (hm x)⟩
  · exact projection_continuous T U _ fun p =>
      ⟨(h p).1, (h p).2.1, (h p).2.2.2.1, hd i p⟩
  · have hn (l) : 0 ≤ F x l (T x x) := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact ⟨div_nonneg (hn i) (hm x).le, (div_le_one (hm x)).mpr
      (Finset.single_le_sum (fun l _ => hn l) (Finset.mem_univ i))⟩
  · exact ⟨(h p).1, (h p).2.1, (h p).2.2.1, (h p).2.2.2.1, hs p i, hb p i,
      hM p, hd i p, fun z hz => ⟨hp p z hz, (he p z hz).2 i⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_global_projections))

end DifferentialGeometry.PDE.RicciFlow
end
