import IndexTheory.EllReg.LapTransfer
import IndexTheory.EllReg.ClosedRegGen
import IndexTheory.Connection.HodgeLaplacianZeroFormConnectionBridge
import IndexTheory.Connection.HodgeLaplacianOneFormConnectionBridge

/-!
# Sequence-level local regularity in degrees zero, one and two

`SeqRegular g Δ`: whenever smooth compactly supported forms `αₙ` are Cauchy in `L²` and weakly
solve `Δ u = 0` on an open set `Ω` in the limit, the limit is represented near every point of `Ω`
by a smooth form. `seqRep_of_model` reduces this to the closed isometric model `(S⁴, gN)`;
`seqRegular_zero`, `seqRegular_one`, `seqRegular_two` prove it for `Δ₀`, `Δ₁`, `Δ₂`.
-/

noncomputable section

open Set Filter Topology Bundle Manifold MeasureTheory DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff

namespace IndexTheory

namespace EllReg

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

private local instance (m : ℕ) : FiniteDimensional ℝ (E4 [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E4)).finiteDimensional_of_finite

private local instance (m : ℕ) :
    TopologicalSpace (TotalSpace ((E4 [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] E4 [⋀^Fin m]→L[ℝ] ℝ)
      (fun x : S4 => (TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (E4 [⋀^Fin m]→L[ℝ] ℝ) (fun x : S4 => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ)
    (E4 [⋀^Fin m]→L[ℝ] ℝ) (fun x : S4 => TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ)

private theorem mei_neg_right_gen {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold 𝓘₄ ∞ X] (gX : SmoothRiemannianMetric 𝓘₄ X) (x : X) {k : ℕ}
    (a b : TangentSpace 𝓘₄ x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt gX x a (-b) = -metricExteriorInnerAt gX x a b := by
  rw [← neg_one_smul ℝ b, mei_smul_right, neg_one_mul]

section ClosedDegrees

private local instance slMeasS : MeasurableSpace S4 := borel S4
private local instance slBorelS : BorelSpace S4 := ⟨rfl⟩

/-- The closed-model regularity statement for an operator `Δ` on `m`-forms on `(S⁴, gN)`. -/
def ClosedRegular {m : ℕ} (gN : SmoothRiemannianMetric 𝓘₄ S4)
    (Δ : DifferentialForm 𝓘₄ S4 m → DifferentialForm 𝓘₄ S4 m) : Prop :=
  ∀ Ω : Set S4, IsOpen Ω → ∀ c₀ ∈ Ω, ∀ α : ℕ → DifferentialForm 𝓘₄ S4 m,
    (∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ y, metricExteriorInnerAt gN y ((α n - α k) y) ((α n - α k) y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) gN ≤ ε) →
    (∀ φ : DifferentialForm 𝓘₄ S4 m, closure {y | φ y ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ y, metricExteriorInnerAt gN y (α n y) (Δ φ y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) gN) atTop (𝓝 0)) →
    ∃ U' : Set S4, IsOpen U' ∧ c₀ ∈ U' ∧ ∃ v : DifferentialForm 𝓘₄ S4 m,
      ∀ φ : DifferentialForm 𝓘₄ S4 m, closure {y | φ y ≠ 0} ⊆ U' →
        Tendsto (fun n => ∫ y, metricExteriorInnerAt gN y (α n y) (φ y)
          ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) gN) atTop
          (𝓝 (∫ y, metricExteriorInnerAt gN y (v y) (φ y)
            ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) gN))

/-- Closed-model regularity from the Gaussian columns, when `formGen = −Δ`. -/
theorem closedRegular_of_column {m : ℕ} (gN : SmoothRiemannianMetric 𝓘₄ S4)
    (K : ContMDiffSection 𝓘₄ ((E4 [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E4 [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : S4 => (TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘₄ x [⋀^Fin m]→L[ℝ] ℝ))
    (Δ : DifferentialForm 𝓘₄ S4 m → DifferentialForm 𝓘₄ S4 m)
    (hcol : ∀ c₀ : S4, ∀ Ω : Set S4, IsOpen Ω → c₀ ∈ Ω → ColumnData gN K c₀ Ω)
    (hgen : ∀ (φ : DifferentialForm 𝓘₄ S4 m) (y : S4),
      formGen gN K (fun z => φ z) y = -Δ φ y) :
    ClosedRegular gN Δ := by
  intro Ω hΩ c₀ hc₀ α hα hweak
  refine exists_smooth_rep_closed_gen (E := E4) (M := S4) (by simp) gN K c₀
    (hcol c₀ Ω hΩ hc₀) α hα (fun φ hφ => ?_)
  have h := (hweak φ hφ).neg
  rw [neg_zero] at h
  refine h.congr (fun n => ?_)
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  show -metricExteriorInnerAt gN y (α n y) (Δ φ y) =
    metricExteriorInnerAt gN y (α n y) (formGen gN K (fun z => φ z) y)
  rw [hgen, mei_neg_right_gen]

theorem closedRegular_zero (gN : SmoothRiemannianMetric 𝓘₄ S4) (oN : ManifoldOrientation 𝓘₄ S4 4) :
    ClosedRegular gN (metricHodgeLaplacianZeroForm gN oN) :=
  closedRegular_of_column gN 0 _
    (fun c₀ _ hΩ hc₀ => exists_zeroForm_column (by simp) gN c₀ hΩ hc₀)
    (fun φ y => by
      show rawBundleConnLap gN ((LeviCivita gN).alternating 0) (fun z => φ z) y -
        (0 : ContMDiffSection 𝓘₄ ((E4 [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E4 [⋀^Fin 0]→L[ℝ] ℝ)) ∞
          (fun x : S4 => (TangentSpace 𝓘₄ x [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ]
            TangentSpace 𝓘₄ x [⋀^Fin 0]→L[ℝ] ℝ)) y (φ y) = _
      rw [ContMDiffSection.coe_zero, Pi.zero_apply, _root_.zero_apply, sub_zero]
      exact rawBundleConnLap_zeroForm_eq_neg_metricHodgeLaplacianZeroForm gN oN φ y)

theorem closedRegular_one (gN : SmoothRiemannianMetric 𝓘₄ S4) (oN : ManifoldOrientation 𝓘₄ S4 4) :
    ClosedRegular gN (metricHodgeLaplacianOneForm gN oN) :=
  closedRegular_of_column gN (oneFormRicciPotential gN) _
    (fun c₀ _ hΩ hc₀ => exists_oneForm_column (by simp) gN c₀ hΩ hc₀)
    (fun φ y => rawBundleConnLap_sub_ricci_eq_neg_metricHodgeLaplacianOneForm gN oN φ y)

theorem closedRegular_two (gN : SmoothRiemannianMetric 𝓘₄ S4) (oN : ManifoldOrientation 𝓘₄ S4 4) :
    ClosedRegular gN (metricHodgeLaplacianTwoForm gN oN) :=
  closedRegular_of_column gN (metricTwoFormCurvaturePotential gN) _
    (fun c₀ _ hΩ hc₀ => twoForm_columnData (by simp) gN c₀ hΩ hc₀)
    (fun φ y => by
      rw [metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub, neg_neg]
      rfl)

end ClosedDegrees

section Transfer

variable {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U] [T2Space U]
  [SigmaCompactSpace U]

private local instance slMeasU : MeasurableSpace U := borel U
private local instance slBorelU : BorelSpace U := ⟨rfl⟩
private local instance slMeasS' : MeasurableSpace S4 := borel S4
private local instance slBorelS' : BorelSpace S4 := ⟨rfl⟩

/-- **Sequence-level local regularity** of an operator `Δ` on `m`-forms. -/
def SeqRegular {m : ℕ} (g : SmoothRiemannianMetric 𝓘₄ U)
    (Δ : DifferentialForm 𝓘₄ U m → DifferentialForm 𝓘₄ U m) : Prop :=
  ∀ Ω : Set U, IsOpen Ω → ∀ p ∈ Ω, ∀ α : ℕ → DifferentialForm 𝓘₄ U m,
    (∀ n, IsCompact (closure {x | α n x ≠ 0})) →
    (∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x, metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g ≤ ε) →
    (∀ ψ : DifferentialForm 𝓘₄ U m, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (Δ ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) atTop (𝓝 0)) →
    ∃ U' : Set U, IsOpen U' ∧ p ∈ U' ∧ ∃ v : DifferentialForm 𝓘₄ U m,
      ∀ φ : DifferentialForm 𝓘₄ U m, IsCompact (closure {x | φ x ≠ 0}) →
        closure {x | φ x ≠ 0} ⊆ U' →
        Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (φ x)
          ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) atTop
          (𝓝 (∫ x, metricExteriorInnerAt g x (v x) (φ x)
            ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g))

theorem integrable_mei_of_isCompact (g : SmoothRiemannianMetric 𝓘₄ U) {k : ℕ}
    (α β : DifferentialForm 𝓘₄ U k) (hα : IsCompact (closure {x | α x ≠ 0})) :
    Integrable (fun x => metricExteriorInnerAt g x (α x) (β x))
      (riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘₄) (M := U) g
  refine (contMDiff_metricExteriorInnerAt g α β).continuous.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro' hα isClosed_closure (fun x hx => ?_)
  have h0 : α x = 0 := by
    by_contra h
    exact hx (subset_closure h)
  rw [h0, metricExteriorInnerAt_zero_left]

variable {g : SmoothRiemannianMetric 𝓘₄ U} {o : ManifoldOrientation 𝓘₄ U 4} {p : U}

/-- **Reduction to the closed model.** -/
theorem seqRep_of_model {m : ℕ} (M : IsoModel g o p)
    (ΔU : DifferentialForm 𝓘₄ U m → DifferentialForm 𝓘₄ U m)
    (ΔN : DifferentialForm 𝓘₄ S4 m → DifferentialForm 𝓘₄ S4 m)
    (hsuppU : ∀ ψ, closure {x | ΔU ψ x ≠ 0} ⊆ closure {x | ψ x ≠ 0})
    (hsuppN : ∀ φ, closure {y | ΔN φ y ≠ 0} ⊆ closure {y | φ y ≠ 0})
    (hpull : ∀ (cU : C^∞⟮𝓘₄, U; 𝓘(ℝ), ℝ⟯) (hcU : tsupport cU ⊆ M.W) {C₀ : Set U},
      IsCompact C₀ → ∀ {O : Opens U}, C₀ ⊆ O → O ≤ M.V → (∀ x ∈ O, cU x = 1) →
      ∀ {φ : DifferentialForm 𝓘₄ S4 m}, SupportedIn M C₀ φ →
        pullForm M cU hcU (ΔN φ) = ΔU (pullForm M cU hcU φ))
    (hclosed : ClosedRegular M.gN ΔN)
    {Ω : Set U} (hΩ : IsOpen Ω) (hpΩ : p ∈ Ω) (α : ℕ → DifferentialForm 𝓘₄ U m)
    (hαc : ∀ n, IsCompact (closure {x | α n x ≠ 0}))
    (hα : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ x, metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g ≤ ε)
    (hweak : ∀ ψ : DifferentialForm 𝓘₄ U m, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (ΔU ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) atTop (𝓝 0)) :
    ∃ U' : Set U, IsOpen U' ∧ p ∈ U' ∧ ∃ v : DifferentialForm 𝓘₄ U m,
      ∀ φ : DifferentialForm 𝓘₄ U m, IsCompact (closure {x | φ x ≠ 0}) →
        closure {x | φ x ≠ 0} ⊆ U' →
        Tendsto (fun n => ∫ x, metricExteriorInnerAt g x (α n x) (φ x)
          ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g) atTop
          (𝓝 (∫ x, metricExteriorInnerAt g x (v x) (φ x)
            ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g)) := by
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E4 U
  -- (a) the transfer cutoff
  obtain ⟨L₁, hL₁, hpL₁, hL₁W⟩ := exists_compact_subset M.isOpen_W M.mem_W
  obtain ⟨cU, hcU1, hcU0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘₄
    (n := (⊤ : ℕ∞)) (isClosed_singleton (x := p)) (singleton_subset_iff.mpr hpL₁)
  have hcU : tsupport cU ⊆ M.W := by
    refine (closure_minimal (fun x hx => ?_) hL₁.isClosed).trans hL₁W
    by_contra h
    exact hx (hcU0 x h)
  obtain ⟨O₁, hO₁1, hO₁o, hpO₁⟩ :=
    mem_nhds_iff.mp ((eventually_nhdsSet_iff_forall.mp hcU1) p rfl)
  -- (b) nested neighbourhoods inside `Ω`
  obtain ⟨L₂, hL₂, hpL₂, hL₂O⟩ := exists_compact_subset ((hO₁o.inter M.isOpen_W).inter hΩ)
    ⟨⟨hpO₁, M.mem_W⟩, hpΩ⟩
  obtain ⟨θ, hθ1, hθ0, hθr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘₄
    (n := (⊤ : ℕ∞)) (isClosed_singleton (x := p)) (singleton_subset_iff.mpr hpL₂)
  obtain ⟨O₂, hO₂1, hO₂o, hpO₂⟩ :=
    mem_nhds_iff.mp ((eventually_nhdsSet_iff_forall.mp hθ1) p rfl)
  obtain ⟨L₃, hL₃, hpL₃, hL₃O₂⟩ := exists_compact_subset hO₂o hpO₂
  obtain ⟨L₄, hL₄, hpL₄, hL₄O₃⟩ := exists_compact_subset isOpen_interior hpL₃
  have hO₂L₂ : O₂ ⊆ L₂ := by
    intro x hx
    by_contra h
    have h1 := hθ0 x h
    rw [hO₂1 hx] at h1
    exact one_ne_zero h1
  have hL₃L₂ : L₃ ⊆ L₂ := hL₃O₂.trans hO₂L₂
  have hcL₂ : ∀ x ∈ L₂, cU x = 1 := fun x hx => hO₁1 (hL₂O hx).1.1
  have hL₂V : L₂ ⊆ M.V := fun x hx => M.W_subset (hL₂O hx).1.2
  have hL₂Ω : L₂ ⊆ Ω := fun x hx => (hL₂O hx).2
  have hpV : p ∈ M.V := M.W_subset M.mem_W
  -- (d) the transplanted sequence
  let ψ : ℕ → DifferentialForm 𝓘₄ U m := fun n => Weyl.formCutoff θ θ.contMDiff (α n)
  have hψ0 : ∀ n, ∀ x ∉ L₂, ψ n x = 0 := fun n x hx => by
    rw [Weyl.formCutoff_apply, hθ0 x hx, zero_smul]
  choose αN hαS hαeq using fun n => exists_pullForm_eq M cU hcU hL₂ hcL₂ (ψ n) (hψ0 n)
  -- (e) the transplanted sequence is Cauchy in `L²`
  have hαC : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ y, metricExteriorInnerAt M.gN y ((αN n - αN k) y) ((αN n - αN k) y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN ≤ ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := hα ε hε
    refine ⟨n₀, fun n hn k hk => ?_⟩
    have hS := (hαS n).sub M (hαS k)
    have h1 : ∫ y, metricExteriorInnerAt M.gN y ((αN n - αN k) y) ((αN n - αN k) y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN =
        metricFormL2Inner g (ψ n - ψ k) (ψ n - ψ k) := by
      rw [← hαeq n, ← hαeq k, ← pullForm_sub M cU hcU,
        metricFormL2Inner_pullForm M cU hcU hcL₂ hS hS]
      rfl
    rw [h1]
    have hcpt : IsCompact (closure {x | (α n - α k) x ≠ 0}) := by
      refine ((hαc n).union (hαc k)).of_isClosed_subset isClosed_closure ?_
      refine closure_minimal (fun x hx => ?_) ((hαc n).isClosed.union (hαc k).isClosed)
      by_contra h
      simp only [mem_union, not_or] at h
      have h1 : α n x = 0 := by
        by_contra h'
        exact h.1 (subset_closure h')
      have h2 : α k x = 0 := by
        by_contra h'
        exact h.2 (subset_closure h')
      exact hx (by rw [DifferentialForm.sub_apply, h1, h2, smul_zero, add_zero])
    have h2 : metricFormL2Inner g (ψ n - ψ k) (ψ n - ψ k) ≤
        ∫ x, metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x)
          ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g := by
      refine integral_mono_of_nonneg (Eventually.of_forall (fun x =>
        metricExteriorInnerAt_self_nonneg g x _))
        (integrable_mei_of_isCompact g _ _ hcpt) (Eventually.of_forall (fun x => ?_))
      have heq : (ψ n - ψ k) x = θ x • (α n - α k) x := by
        simp only [DifferentialForm.sub_apply, ψ, Weyl.formCutoff_apply, smul_add,
          smul_comm (θ x)]
      show metricExteriorInnerAt g x ((ψ n - ψ k) x) ((ψ n - ψ k) x) ≤
        metricExteriorInnerAt g x ((α n - α k) x) ((α n - α k) x)
      rw [heq, metricExteriorInnerAt_smul_left, mei_smul_right, ← mul_assoc]
      have hθ01 := hθr x
      have hθθ : θ x * θ x ≤ 1 := by nlinarith [hθ01.1, hθ01.2]
      exact mul_le_of_le_one_left (metricExteriorInnerAt_self_nonneg g x _) hθθ
    exact h2.trans (hn₀ n hn k hk)
  -- (f) the weak equation on the model
  let ΩN : Set S4 := imageSet M (interior L₃)
  have hΩo : IsOpen ΩN := isOpen_imageSet M isOpen_interior
  let c₀ : S4 := M.Ψ ⟨p, hpV⟩
  have hc₀Ω : c₀ ∈ ΩN := ⟨⟨p, hpV⟩, hpL₃, rfl⟩
  let Oo : Opens U := ⟨O₁ ∩ M.W, hO₁o.inter M.isOpen_W⟩
  have hL₃Oo : L₃ ⊆ Oo := fun x hx => (hL₂O (hL₃L₂ hx)).1
  have hOoV : Oo ≤ M.V := fun x hx => M.W_subset hx.2
  have hOo1 : ∀ x ∈ Oo, cU x = 1 := fun x hx => hO₁1 hx.1
  have hweakN : ∀ φ : DifferentialForm 𝓘₄ S4 m, closure {y | φ y ≠ 0} ⊆ ΩN →
      Tendsto (fun n => ∫ y, metricExteriorInnerAt M.gN y (αN n y) (ΔN φ y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN) atTop (𝓝 0) := by
    intro φ hφΩ
    have hφS : SupportedIn M L₃ φ := supportedIn_of_closure_subset M interior_subset hφΩ
    have hΔS : SupportedIn M L₃ (ΔN φ) :=
      supportedIn_of_closure_subset M interior_subset ((hsuppN φ).trans hφΩ)
    let ψφ := pullForm M cU hcU φ
    have hψφ0 : ∀ x ∉ L₃, ψφ x = 0 := by
      intro x hx
      by_cases hxV : x ∈ M.V
      · rw [pullForm_apply_of_mem M cU hcU φ hxV, hφS.1 ⟨x, hxV⟩ hx]
        exact smul_comp_zero_alt _ _
      · exact pullForm_apply_of_eq_zero M cU hcU φ
          (image_eq_zero_of_notMem_tsupport fun h => hxV (M.W_subset (hcU h)))
    have hψsub : closure {x | ψφ x ≠ 0} ⊆ L₃ :=
      closure_minimal (fun x hx => by by_contra h; exact hx (hψφ0 x h)) hL₃.isClosed
    have hψc : IsCompact (closure {x | ψφ x ≠ 0}) := hL₃.of_isClosed_subset isClosed_closure hψsub
    have hΔψ := hpull cU hcU hL₃ hL₃Oo hOoV hOo1 hφS
    have hlim := hweak ψφ hψc (hψsub.trans (hL₃L₂.trans hL₂Ω))
    refine hlim.congr (fun n => ?_)
    have h3 : ∫ y, metricExteriorInnerAt M.gN y (αN n y) (ΔN φ y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN =
        metricFormL2Inner g (ψ n) (ΔU ψφ) := by
      rw [← hαeq n, ← hΔψ, metricFormL2Inner_pullForm M cU hcU hcL₂ (hαS n)
        (hΔS.mono_set M hL₃L₂)]
      rfl
    rw [h3]
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    show metricExteriorInnerAt g x (α n x) (ΔU ψφ x) =
      metricExteriorInnerAt g x (ψ n x) (ΔU ψφ x)
    rw [Weyl.formCutoff_apply, metricExteriorInnerAt_smul_left]
    by_cases hx0 : ΔU ψφ x = 0
    · rw [hx0, metricExteriorInnerAt_symm g x _ 0, metricExteriorInnerAt_zero_left, mul_zero]
    · have hxL : x ∈ L₃ := hψsub (hsuppU ψφ (subset_closure hx0))
      rw [hO₂1 (hL₃O₂ hxL), one_mul]
  -- (g) the closed model
  obtain ⟨U'N, hU'No, hc₀U, vN, hvN⟩ := hclosed ΩN hΩo c₀ hc₀Ω αN hαC hweakN
  -- (h) the representing form on `U`
  have : LocallyCompactSpace S4 := ChartedSpace.locallyCompactSpace E4 S4
  let S : Set U := Subtype.val '' ((fun z : M.V => (M.Ψ z : S4)) ⁻¹' U'N)
  have hSo : IsOpen S := M.V.isOpen.isOpenMap_subtype_val _
    (hU'No.preimage (continuous_subtype_val.comp M.Ψ.continuous))
  let V'' : Set U := S ∩ interior L₄
  have hV''o : IsOpen V'' := hSo.inter isOpen_interior
  have hpV'' : p ∈ V'' := ⟨⟨⟨p, hpV⟩, hc₀U, rfl⟩, hpL₄⟩
  have hL₄V : L₄ ⊆ M.V := fun x hx => hL₂V (hL₃L₂ (interior_subset (hL₄O₃ hx)))
  have hA : IsCompact (imageSet M L₄) := isCompact_imageSet M hL₄ hL₄V
  have hAΩ : imageSet M L₄ ⊆ ΩN := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hL₄O₃ hz, rfl⟩
  obtain ⟨K', hK', hAK', hK'Ω⟩ := exists_compact_between hA hΩo hAΩ
  obtain ⟨cN, hcN1, hcN0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘₄ (M := S4)
    (n := (⊤ : ℕ∞)) hA.isClosed hAK'
  let vS : DifferentialForm 𝓘₄ S4 m := Weyl.formCutoff cN cN.contMDiff vN
  have hvS : SupportedIn M L₂ vS := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have hxK : (M.Ψ x : S4) ∉ K' := by
        intro hK
        obtain ⟨z, hz, hzx⟩ := hK'Ω hK
        have hzx' : z = x := M.Ψ.injective (Subtype.ext hzx)
        exact hx (hL₃L₂ (interior_subset (hzx' ▸ hz)))
      show cN (M.Ψ x) • vN (M.Ψ x) = 0
      rw [hcN0 _ hxK, zero_smul]
    · have hyK : y ∉ K' := by
        intro hK
        obtain ⟨z, -, hz⟩ := hK'Ω hK
        exact hy (hz ▸ (M.Ψ z).property)
      show cN y • vN y = 0
      rw [hcN0 _ hyK, zero_smul]
  refine ⟨V'', hV''o, hpV'', pullForm M cU hcU vS, fun ψt hψc hψV => ?_⟩
  -- (i) identification on test forms
  have hCL₄ : closure {x | ψt x ≠ 0} ⊆ L₄ := hψV.trans (inter_subset_right.trans interior_subset)
  have hCL₂ : closure {x | ψt x ≠ 0} ⊆ L₂ :=
    hCL₄.trans (fun x hx => hL₃L₂ (interior_subset (hL₄O₃ hx)))
  obtain ⟨φ, hφS, hφeq⟩ := exists_pullForm_eq M cU hcU hψc (fun x hx => hcL₂ x (hCL₂ hx)) ψt
    (fun x hx => by by_contra h; exact hx (subset_closure h))
  have hφS₂ := hφS.mono_set M hCL₂
  have hCV : closure {x | ψt x ≠ 0} ⊆ M.V := hCL₂.trans hL₂V
  have hIC : IsCompact (imageSet M (closure {x | ψt x ≠ 0})) := isCompact_imageSet M hψc hCV
  have hφsupp : closure {y | φ y ≠ 0} ⊆ imageSet M (closure {x | ψt x ≠ 0}) :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (hφS.eq_zero_of_not_mem M h)) hIC.isClosed
  have hφU' : closure {y | φ y ≠ 0} ⊆ U'N := by
    refine hφsupp.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨z', hz'U, hz'z⟩, -⟩ := hψV hz
    have hzz : z' = z := Subtype.ext hz'z
    exact hzz ▸ hz'U
  have hlimL := hvN φ hφU'
  have hseq : ∀ n, ∫ x, metricExteriorInnerAt g x (α n x) (ψt x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g =
      ∫ y, metricExteriorInnerAt M.gN y (αN n y) (φ y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN := by
    intro n
    have h1 : ∫ x, metricExteriorInnerAt g x (α n x) (ψt x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = metricFormL2Inner g (ψ n) ψt := by
      refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
      show metricExteriorInnerAt g x (α n x) (ψt x) = metricExteriorInnerAt g x (ψ n x) (ψt x)
      rw [Weyl.formCutoff_apply, metricExteriorInnerAt_smul_left]
      by_cases hx0 : ψt x = 0
      · rw [hx0, metricExteriorInnerAt_symm g x _ 0, metricExteriorInnerAt_zero_left, mul_zero]
      · have hxL : x ∈ L₄ := hCL₄ (subset_closure hx0)
        rw [hO₂1 (hL₃O₂ (interior_subset (hL₄O₃ hxL))), one_mul]
    rw [h1, ← hαeq n, ← hφeq, metricFormL2Inner_pullForm M cU hcU hcL₂ (hαS n) hφS₂]
    rfl
  have hRHS : ∫ y, metricExteriorInnerAt M.gN y (vN y) (φ y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN =
      ∫ x, metricExteriorInnerAt g x (pullForm M cU hcU vS x) (ψt x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g := by
    show _ = metricFormL2Inner g (pullForm M cU hcU vS) ψt
    rw [← hφeq, metricFormL2Inner_pullForm M cU hcU hcL₂ hvS hφS₂]
    refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
    show metricExteriorInnerAt M.gN y (vN y) (φ y) =
      metricExteriorInnerAt M.gN y (cN y • vN y) (φ y)
    rw [metricExteriorInnerAt_smul_left]
    by_cases hy0 : φ y = 0
    · rw [hy0, metricExteriorInnerAt_symm M.gN y _ 0, metricExteriorInnerAt_zero_left, mul_zero]
    · have hyA : y ∈ imageSet M L₄ := by
        obtain ⟨z, hz, rfl⟩ := hφsupp (subset_closure hy0)
        exact ⟨z, hCL₄ hz, rfl⟩
      rw [((eventually_nhdsSet_iff_forall.mp hcN1) y hyA).self_of_nhds, one_mul]
  rw [← hRHS]
  exact hlimL.congr (fun n => (hseq n).symm)

/-- **Sequence-level regularity for `Δ₀`.** -/
theorem seqRegular_zero (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4) :
    SeqRegular g (metricHodgeLaplacianZeroForm g o) := by
  intro Ω hΩ p hp α hαc hα hweak
  obtain ⟨M⟩ := exists_isoModel g o p
  exact seqRep_of_model M _ (metricHodgeLaplacianZeroForm M.gN M.oN)
    (closure_support_hodgeLap0_subset g o) (closure_support_hodgeLap0_subset M.gN M.oN)
    (fun cU hcU _ hC₀ _ hC₀O hOV hO1 _ hφ =>
      pullForm_hodgeLaplacianZeroForm M cU hcU hC₀ hC₀O hOV hO1 hφ)
    (closedRegular_zero M.gN M.oN) hΩ hp α hαc hα hweak

/-- **Sequence-level regularity for `Δ₁`.** -/
theorem seqRegular_one (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4) :
    SeqRegular g (metricHodgeLaplacianOneForm g o) := by
  intro Ω hΩ p hp α hαc hα hweak
  obtain ⟨M⟩ := exists_isoModel g o p
  exact seqRep_of_model M _ (metricHodgeLaplacianOneForm M.gN M.oN)
    (closure_support_hodgeLap1_subset g o) (closure_support_hodgeLap1_subset M.gN M.oN)
    (fun cU hcU _ hC₀ _ hC₀O hOV hO1 _ hφ =>
      pullForm_hodgeLaplacianOneForm M cU hcU hC₀ hC₀O hOV hO1 hφ)
    (closedRegular_one M.gN M.oN) hΩ hp α hαc hα hweak

/-- **Sequence-level regularity for `Δ₂`.** -/
theorem seqRegular_two (g : SmoothRiemannianMetric 𝓘₄ U) (o : ManifoldOrientation 𝓘₄ U 4) :
    SeqRegular g (metricHodgeLaplacianTwoForm g o) := by
  intro Ω hΩ p hp α hαc hα hweak
  obtain ⟨M⟩ := exists_isoModel g o p
  exact seqRep_of_model M _ (metricHodgeLaplacianTwoForm M.gN M.oN)
    (closure_support_hodgeLap2_subset g o) (closure_support_hodgeLap2_subset M.gN M.oN)
    (fun cU hcU _ hC₀ _ hC₀O hOV hO1 _ hφ =>
      pullForm_hodgeLaplacianTwoForm M cU hcU hC₀ hC₀O hOV hO1 hφ)
    (closedRegular_two M.gN M.oN) hΩ hp α hαc hα hweak

end Transfer

end EllReg

end IndexTheory
