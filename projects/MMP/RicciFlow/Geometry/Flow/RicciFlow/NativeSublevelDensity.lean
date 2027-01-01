/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelGraph

/-! # Smooth multipliers in the Dirichlet graph norm -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Smooth zero-value approximation with no interior matching requirement. -/
def nativeSublevelDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (u : M → ℝ) : Prop :=
  let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
  ∀ ε : ℝ, 0 < ε →
    ∃ v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ x, ρ x = l → v x = 0) ∧
      Integrable (nativeGraphSquare g (fun x => v x - u x)) μ ∧
      (∫ x, nativeGraphSquare g (fun y => v y - u y) x ∂μ) ≤ ε

/-- One fixed smooth multiplier controls both first-order and graph errors. -/
def nativeSublevelMultiplierContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
    RegularLevel (E := E) ρ l →
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
    let T := fun (f : M → ℝ) x => f x ^ 2 + normGradSqFun g f x
    ∀ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∃ C : ℝ, 1 ≤ C ∧
      ∀ f : M → ℝ, (∀ x, ρ x < l → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f x) →
        let h := fun x => χ x * f x
        (Integrable (T f) μ → Integrable (T h) μ ∧
          (∫ x, T h x ∂μ) ≤ C * ∫ x, T f x ∂μ) ∧
        (Integrable (nativeGraphSquare g f) μ → Integrable (nativeGraphSquare g h) μ ∧
          (∫ x, nativeGraphSquare g h x ∂μ) ≤ C * ∫ x, nativeGraphSquare g f x ∂μ)

/-- Localize a trace and recover interior agreement from plain graph density. -/
def nativeSublevelDensityContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
    RegularLevel (E := E) ρ l →
    ∀ u : M → ℝ, nativeSublevelTrace g ρ l u →
      (∀ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, nativeSublevelTrace g ρ l (fun x => χ x * u x)) ∧
      (nativeSublevelDensity g ρ l u → nativeSublevelGraphCore g ρ l u)

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open private in_open_sublevel from RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelGraph
open private inclusion_jets from RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelJets

private lemma product_numbers {a b c d A B G z : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : G ≤ 2 * (a ^ 2 * B + b ^ 2 * A)) (hz : z ^ 2 ≤ A * B) :
    (a * b) ^ 2 + G ≤ 23 * (a ^ 2 + A + c ^ 2) * (b ^ 2 + B) ∧
    (a * b) ^ 2 + G + (a * d + b * c + 2 * z) ^ 2 ≤
      23 * (a ^ 2 + A + c ^ 2) * (b ^ 2 + B + d ^ 2) := by
  have h₁ : (a * b) ^ 2 + G ≤ 5 * (a ^ 2 + A + c ^ 2) * (b ^ 2 + B) := by
    linarith only [hg, sq_nonneg (a * b), mul_nonneg (sq_nonneg a) hb,
      mul_nonneg ha (sq_nonneg b), mul_nonneg ha hb, sq_nonneg (c * b),
      mul_nonneg (sq_nonneg c) hb]
  have h₂ : (a * d + b * c + 2 * z) ^ 2 ≤
      3 * ((a * d) ^ 2 + (b * c) ^ 2 + 4 * z ^ 2) := by
    linarith only [sq_nonneg (a * d - b * c), sq_nonneg (a * d - 2 * z),
      sq_nonneg (b * c - 2 * z)]
  constructor
  · exact h₁.trans (by gcongr; norm_num)
  linarith only [h₁, h₂, hz, sq_nonneg (a * b), mul_nonneg (sq_nonneg a) hb,
    sq_nonneg (a * d), mul_nonneg ha (sq_nonneg b), mul_nonneg ha hb, mul_nonneg ha
      (sq_nonneg d), sq_nonneg (c * b), mul_nonneg (sq_nonneg c) hb, sq_nonneg (c * d)]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma graph_product (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (χ f : M → ℝ) {x : M} (hχ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ x)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f x) :
    let T := fun (v : M → ℝ) => v x ^ 2 + normGradSqFun g v x
    let u := fun y => χ y * f y
    T u ≤ 23 * nativeGraphSquare g χ x * T f ∧
      nativeGraphSquare g u x ≤ 23 * nativeGraphSquare g χ x * nativeGraphSquare g f x := by
  intro T u
  have hd (v : M → ℝ) (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ v x) :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) v y := by
    have h' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 v x := h.of_le (by simp)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp h').mono
      fun _ h₁ => h₁.mdifferentiableAt (by decide)
  have hl := laplacian_mul_at (LeviCivita g) g (hd χ hχ) (hd f hf)
    ((gradientFun_contMDiffAt g hχ).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g hf).mdifferentiableAt (by simp))
  have hg : gradFun g u x = χ x • gradFun g f x + f x • gradFun g χ x :=
    gradientFun_mul g (hd χ hχ).self_of_nhds (hd f hf).self_of_nhds
  have hs (a b : TangentSpace 𝓘(ℝ, E) x) :
      g.inner x (a + b) (a + b) ≤ 2 * (g.inner x a a + g.inner x b b) := by
    have h := metric_inner_self_nonneg g x (a - b)
    simp only [map_add, add_apply, map_sub, sub_apply] at h ⊢
    linarith only [h]
  have he : normGradSqFun g u x ≤
      2 * (χ x ^ 2 * normGradSqFun g f x + f x ^ 2 * normGradSqFun g χ x) := by
    rw [normGradSqFun_def, hg]
    exact (hs _ _).trans (by rw [g.metric_inner_smul_self, g.metric_inner_smul_self]; exact le_rfl)
  unfold T u nativeGraphSquare
  rw [hl]
  exact product_numbers (metric_inner_self_nonneg g x (gradFun g χ x))
    (metric_inner_self_nonneg g x (gradFun g f x)) he (g.metric_inner_cauchy_schwarz_sq x _ _)

private lemma graph_measurable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (hr : RegularLevel (E := E) ρ l)
    (f : M → ℝ) (hf : ∀ x, ρ x < l → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ f x) :
    let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
    AEStronglyMeasurable (fun x => f x ^ 2 + normGradSqFun g f x) μ ∧
      AEStronglyMeasurable (nativeGraphSquare g f) μ := by
  intro μ
  let W := nativeStrictSublevel ρ l
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
  let h := g.restrictOpen W
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) W h
  let u := fun x : W => f x
  have hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u := fun x =>
    (contMDiffAt_subtype_iff (U := W) (x := x)).mpr (hf x x.property)
  have ht : Continuous (fun x : W => f x ^ 2 + normGradSqFun g f x) := by
    convert (hu.continuous.pow 2).add (normGradSqFun_continuous h hu) using 1
    funext x
    exact congrArg (f x ^ 2 + ·) (inclusion_jets g W f x (hf x x.property)).1.symm
  have hd : Continuous (fun x : W => laplacian (LeviCivita g) g f x) := by
    convert (Δ_g_contMDiff h ⟨u, hu⟩).continuous using 1
    funext x
    exact (inclusion_jets g W f x (hf x x.property)).2.2.2.symm.trans (laplacian_levi_eq h hu x)
  have he : MeasurableEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'.measurableEmbedding
  have hm : Measure.map (Subtype.val : W → M) ν = μ := (native_sublevel_volume g ρ l hr).2
  rw [← hm, he.aestronglyMeasurable_map_iff, he.aestronglyMeasurable_map_iff]
  exact ⟨ht.aestronglyMeasurable, (ht.add (hd.pow 2)).aestronglyMeasurable⟩

private lemma transfer_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} {C : ℝ} (hf : Integrable f μ) (hh : AEStronglyMeasurable h μ)
    (hn : ∀ x, 0 ≤ h x) (hb : ∀ᵐ x ∂μ, h x ≤ C * f x) :
    Integrable h μ ∧ (∫ x, h x ∂μ) ≤ C * ∫ x, f x ∂μ := by
  have hi : Integrable h μ := (hf.const_mul C).mono' hh (by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact hx)
  exact ⟨hi, (integral_mono_ae hi (hf.const_mul C) hb).trans_eq (integral_const_mul _ _)⟩

/-- Both error bounds have a constant independent of the function being localized. -/
theorem native_sublevel_multiplier (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelMultiplierContract g := by
  intro ρ l hc hr μ T χ
  have hδ : Continuous (laplacian (LeviCivita g) g χ) := by
    convert (Δ_g_contMDiff g χ).continuous using 1
    exact funext (laplacian_levi_eq g χ.contMDiff)
  have hq : Continuous (nativeGraphSquare g χ) :=
    ((χ.contMDiff.continuous.pow 2).add (normGradSqFun_continuous g χ.contMDiff)).add (hδ.pow 2)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (continuous_const.mul hq : Continuous (fun x => 23 * nativeGraphSquare g χ x)).continuousOn
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro f hf u
  have hm := graph_measurable g ρ l hr u (fun x hx => (χ.contMDiff x).mul (hf x hx))
  have ht (v : M → ℝ) (x) : 0 ≤ T v x :=
    add_nonneg (sq_nonneg _) (metric_inner_self_nonneg g x _)
  have he (v : M → ℝ) (x) : 0 ≤ nativeGraphSquare g v x := add_nonneg (ht v x) (sq_nonneg _)
  have hb : ∀ᵐ x ∂μ, T u x ≤ max 1 C * T f x ∧
      nativeGraphSquare g u x ≤ max 1 C * nativeGraphSquare g f x := by
    filter_upwards [in_open_sublevel g ρ l hr] with x hx
    have hl : 23 * nativeGraphSquare g χ x ≤ max 1 C :=
      (le_abs_self _).trans (((Real.norm_eq_abs _).ge.trans (hC x hx.le)).trans (le_max_right _ _))
    obtain ⟨h₁, h₂⟩ := graph_product g χ f (χ.contMDiff x) (hf x hx)
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hl (ht _ _)),
      h₂.trans (mul_le_mul_of_nonneg_right hl (he _ _))⟩
  exact ⟨fun hi => transfer_bound hi hm.1 (ht _) (hb.mono fun _ h => h.1),
    fun hi => transfer_bound hi hm.2 (he _) (hb.mono fun _ h => h.2)⟩

private lemma multiply_trace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (hc : IsCompact (domain ρ l))
    (hr : RegularLevel (E := E) ρ l) (u : M → ℝ) (hu : nativeSublevelTrace g ρ l u)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    nativeSublevelTrace g ρ l (fun x => χ x * u x) := by
  obtain ⟨C, _, hm⟩ := native_sublevel_multiplier g ρ l hc hr χ
  obtain ⟨hs, hz, hi, hd, v, hv, he, ht⟩ := hu
  unfold nativeSublevelTrace
  intro W μ T
  have hχ := hm u hs
  have h₁ := (hχ.1 hi).1
  have h₂ := (hχ.2 (hi.add hd)).1
  let w : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := fun n =>
    ⟨fun x => χ x * v n x, χ.contMDiff.mul (v n).contMDiff⟩
  refine ⟨fun x hx => (χ.contMDiff x).mul (hs x hx), fun x hx => by
    simp only [hz x hx, mul_zero],
    h₁, ?_, w, fun n => ⟨(hv n).1.mul_left, tsupport_mul_subset_right.trans (hv n).2⟩, ?_⟩
  · have h := h₂.sub h₁
    simpa only [nativeGraphSquare, Pi.sub_def, add_sub_cancel_left] using h
  let e := fun n x => χ x * u x - w n x
  have hb (n : ℕ) : Integrable (T (e n)) μ ∧
      (∫ x, T (e n) x ∂μ) ≤ C * ∫ x, T (fun y => u y - v n y) x ∂μ := by
    have ha := (hm (fun y => u y - v n y)
      (fun x hx => (hs x hx).sub ((v n).contMDiff x))).1 (he n)
    have h : e n = fun x => χ x * (u x - v n x) := funext fun x => (mul_sub _ _ _).symm
    rw [h]
    exact ha
  refine ⟨fun n => (hb n).1, ?_⟩
  have hl := ht.const_mul C
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => integral_nonneg fun x =>
      add_nonneg (sq_nonneg _) (metric_inner_self_nonneg g x _)) (fun n => (hb n).2)

/-- Recover exact agreement on any interior sublevel by cutting off the error.
The multiplier is chosen before the approximation tolerance. -/
theorem native_sublevel_density (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeSublevelDensityContract g := by
  intro ρ l hc hr u hu
  refine ⟨multiply_trace g ρ l hc hr u hu, ?_⟩
  intro hden
  unfold nativeSublevelGraphCore
  intro μ r hrl ε hε
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hdis : Disjoint {x | ρ x ≤ r} {x | l ≤ ρ x} :=
    disjoint_left.mpr fun _ hx hy => (not_le.mpr hrl) (le_trans hy hx)
  obtain ⟨χ, h₀, h₁, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E)
    (isClosed_le ρ.contMDiff.continuous continuous_const)
    (isClosed_le continuous_const ρ.contMDiff.continuous) hdis (n := ⊤)
  obtain ⟨C, hC, hmul⟩ := native_sublevel_multiplier g ρ l hc hr χ
  have hp := zero_lt_one.trans_le hC
  obtain ⟨v, hz, hi, he⟩ := hden (ε / C) (div_pos hε hp)
  let w := fun x => u x + χ x * (v x - u x)
  have hw (x : M) (hx : l ≤ ρ x) : w =ᶠ[𝓝 x] (v : M → ℝ) := by
    filter_upwards [h₁.filter_mono (nhds_le_nhdsSet (show x ∈ {y | l ≤ ρ y} from hx))] with y hy
    dsimp only [w]
    rw [hy, one_mul, add_comm, sub_add_cancel]
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w := by
    intro x
    rcases lt_or_ge (ρ x) l with hx | hx
    · have hu' := hu.1 x hx
      exact hu'.add ((χ.contMDiff x).mul ((v.contMDiff x).sub hu'))
    exact (v.contMDiff x).congr_of_eventuallyEq (hw x hx)
  refine ⟨⟨w, hs⟩, fun x hx => (hw x hx.ge).self_of_nhds.trans (hz x hx), ?_, ?_⟩
  · intro x hx
    change w x = u x
    unfold w
    rw [h₀.self_of_nhdsSet x hx.le, zero_mul, add_zero]
  have h := (hmul (fun x => v x - u x)
    (fun x hx => (v.contMDiff x).sub (hu.1 x hx))).2 hi
  have hw' : (fun x => w x - u x) = fun x => χ x * (v x - u x) :=
    funext fun x => add_sub_cancel_left _ _
  change Integrable (nativeGraphSquare g (fun x => w x - u x)) μ ∧
    (∫ x, nativeGraphSquare g (fun y => w y - u y) x ∂μ) ≤ ε
  rw [hw']
  exact ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left he hp.le).trans_eq
    (mul_div_cancel₀ ε hp.ne'))⟩

end DifferentialGeometry.PDE.RicciFlow
end
