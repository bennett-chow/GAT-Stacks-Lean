import IndexTheory.Hodge.WeylGlue
import IndexTheory.EllReg.ModelTransfer
import IndexTheory.EllReg.ClosedRegularity
import IndexTheory.Connection.HodgeLaplacianConnectionBridge

/-!
# Weyl's lemma for two-forms on an oriented Riemannian four-manifold

`locallyRepresented_of_weak`: a weakly closed and coclosed `L²` two-form is, near every point,
represented by a smooth two-form. The proof transplants the problem to the closed isometric model
`(S⁴, gN)` of `exists_isoModel` (forms are pulled back by `pullForm`), where
`exists_smooth_rep_closed` applies. With `weakHarmonicTwoFormsSmooth_of_local` this gives
`WeakHarmonicTwoFormsSmooth g o` (`weakHarmonicTwoFormsSmooth`).
-/

noncomputable section

open Set Filter Topology Bundle Manifold MeasureTheory DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory

namespace EllReg

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

section Support

variable {X : Type} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold 𝓘₄ ∞ X]

theorem closure_support_star2_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 2) :
    closure {x | metricHodgeStarTwoForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} :=
  closure_mono fun x hx h0 => hx (by
    rw [← metricExteriorInnerAt_self_eq_zero g x, metricExteriorInnerAt_hodgeStarTwoForm, h0,
      metricExteriorInnerAt_zero_left])

theorem closure_support_star3_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 3) :
    closure {x | metricHodgeStarThreeForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} :=
  closure_mono fun x hx h0 => hx (by
    rw [← metricExteriorInnerAt_self_eq_zero g x, metricExteriorInnerAt_hodgeStarThreeForm, h0,
      metricExteriorInnerAt_zero_left])

theorem closure_support_neg_subset {k : ℕ} (α : DifferentialForm 𝓘₄ X k) :
    closure {x | (-α) x ≠ 0} ⊆ closure {x | α x ≠ 0} :=
  closure_mono fun x hx h0 => hx (by simp [DifferentialForm.neg_apply, h0])

theorem closure_support_add_subset {k : ℕ} (α β : DifferentialForm 𝓘₄ X k) :
    closure {x | (α + β) x ≠ 0} ⊆ closure {x | α x ≠ 0} ∪ closure {x | β x ≠ 0} := by
  rw [← closure_union]
  refine closure_mono fun x hx => ?_
  by_contra h
  simp only [mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hx (by rw [DifferentialForm.add_apply, h.1, h.2, add_zero])

/-- The Hodge Laplacian of two-forms does not enlarge supports. -/
theorem closure_support_hodgeLap2_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 2) :
    closure {x | metricHodgeLaplacianTwoForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} := by
  rw [metricHodgeLaplacianTwoForm_apply]
  refine (closure_support_add_subset _ _).trans (union_subset ?_ ?_)
  · refine (Weyl.closure_support_exteriorDerivative_subset _).trans ?_
    rw [metricCodifferentialTwoForm_apply]
    refine (closure_support_neg_subset _).trans ((closure_support_star3_subset g o _).trans ?_)
    exact (Weyl.closure_support_exteriorDerivative_subset _).trans
      (closure_support_star2_subset g o α)
  · rw [metricCodifferentialThreeForm_apply]
    refine (closure_support_neg_subset _).trans ((closure_support_star2_subset g o _).trans ?_)
    refine (Weyl.closure_support_exteriorDerivative_subset _).trans
      ((closure_support_star3_subset g o _).trans ?_)
    exact Weyl.closure_support_exteriorDerivative_subset α

end Support

section Transfer

variable {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U] [T2Space U]
  [SigmaCompactSpace U]

private local instance wlMeasU : MeasurableSpace U := borel U
private local instance wlBorelU : BorelSpace U := ⟨rfl⟩
private local instance wlMeasS : MeasurableSpace S4 := borel S4
private local instance wlBorelS : BorelSpace S4 := ⟨rfl⟩

variable {g : SmoothRiemannianMetric 𝓘₄ U} {o : ManifoldOrientation 𝓘₄ U 4} {p : U}

omit [SigmaCompactSpace U] in
theorem SupportedIn.mono_set (M : IsoModel g o p) {C₀ C₁ : Set U} (h : C₀ ⊆ C₁) {k : ℕ}
    {φ : DifferentialForm 𝓘₄ S4 k} (hφ : SupportedIn M C₀ φ) : SupportedIn M C₁ φ :=
  ⟨fun x hx => hφ.1 x (fun h' => hx (h h')), hφ.2⟩

omit [SigmaCompactSpace U] in
theorem SupportedIn.sub (M : IsoModel g o p) {C₀ : Set U} {k : ℕ}
    {φ φ' : DifferentialForm 𝓘₄ S4 k} (hφ : SupportedIn M C₀ φ) (hφ' : SupportedIn M C₀ φ') :
    SupportedIn M C₀ (φ - φ') :=
  ⟨fun x hx => by rw [DifferentialForm.sub_apply, hφ.1 x hx, hφ'.1 x hx, smul_zero, add_zero],
    fun y hy => by rw [DifferentialForm.sub_apply, hφ.2 y hy, hφ'.2 y hy, smul_zero, add_zero]⟩

omit [SigmaCompactSpace U] in
theorem pullForm_sub (M : IsoModel g o p) (cU : C^∞⟮𝓘₄, U; 𝓘(ℝ), ℝ⟯) (hcU : tsupport cU ⊆ M.W)
    {k : ℕ} (φ φ' : DifferentialForm 𝓘₄ S4 k) :
    pullForm M cU hcU (φ - φ') = pullForm M cU hcU φ - pullForm M cU hcU φ' := by
  rw [sub_eq_add_neg, pullForm_add, pullForm_neg, ← sub_eq_add_neg]

omit [SigmaCompactSpace U] in
/-- A form whose support lies in the image of `O ⊆ C` is supported in `C`. -/
theorem supportedIn_of_closure_subset (M : IsoModel g o p) {O C : Set U} (hOC : O ⊆ C)
    {k : ℕ} {φ : DifferentialForm 𝓘₄ S4 k} (hφ : closure {y | φ y ≠ 0} ⊆ imageSet M O) :
    SupportedIn M C φ := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · by_contra h
    obtain ⟨z, hz, hzx⟩ := hφ (subset_closure h)
    have hzx' : z = x := M.Ψ.injective (Subtype.ext hzx)
    exact hx (hOC (hzx' ▸ hz))
  · by_contra h
    obtain ⟨z, -, hz⟩ := hφ (subset_closure h)
    exact hy (hz ▸ (M.Ψ z).property)

theorem mei_neg_right_ellreg {X : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold 𝓘₄ ∞ X] (gX : SmoothRiemannianMetric 𝓘₄ X) (x : X)
    (a b : TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricExteriorInnerAt gX x a (-b) = -metricExteriorInnerAt gX x a b := by
  rw [← neg_one_smul ℝ b, mei_smul_right, neg_one_mul]

omit [SigmaCompactSpace U] in
/-- The image of an open set of `V` under the model diffeomorphism is open in `S⁴`. -/
theorem isOpen_imageSet (M : IsoModel g o p) {O : Set U} (hO : IsOpen O) :
    IsOpen (imageSet M O) := by
  have h1 : IsOpen ((Subtype.val : M.V → U) ⁻¹' O) := hO.preimage continuous_subtype_val
  have h2 : IsOpen ((fun z : M.V => M.Ψ z) '' ((Subtype.val : M.V → U) ⁻¹' O)) :=
    M.Ψ.toHomeomorph.isOpenMap _ h1
  have h3 := M.V'.isOpen.isOpenMap_subtype_val _ h2
  convert h3 using 1
  rw [imageSet, Set.image_image]

/-- **Weyl's lemma, local form.** -/
theorem locallyRepresented_of_weak (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) (w : L2TwoFormHilbert g)
    (hco : ∀ φ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {p | φ p ≠ 0}) →
      ∀ hd : DifferentialForm.exteriorDerivative φ ∈ l2TwoForms g, ⟪w, toL2Hilbert g _ hd⟫ = 0)
    (hcl : ∀ θ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {p | θ p ≠ 0}) →
      ∀ hd : metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative θ) ∈ l2TwoForms g,
        ⟪w, toL2Hilbert g _ hd⟫ = 0) :
    Weyl.LocallyRepresented g w := by
  intro p
  obtain ⟨M⟩ := exists_isoModel g o p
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
  -- (b) nested neighbourhoods
  obtain ⟨L₂, hL₂, hpL₂, hL₂O⟩ := exists_compact_subset (hO₁o.inter M.isOpen_W) ⟨hpO₁, M.mem_W⟩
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
  have hcL₂ : ∀ x ∈ L₂, cU x = 1 := fun x hx => hO₁1 (hL₂O hx).1
  have hL₂V : L₂ ⊆ M.V := fun x hx => M.W_subset (hL₂O hx).2
  have hpV : p ∈ M.V := M.W_subset M.mem_W
  -- (c) smooth approximants of `w`
  obtain ⟨xs, hxs, hxlim⟩ := mem_closure_iff_seq_limit.mp
    ((UniformSpace.Completion.denseRange_coe (α := L2TwoForm g)) w)
  choose h hh using hxs
  let hf : ℕ → DifferentialForm 𝓘₄ U 2 := fun n => L2TwoForm.form g (h n)
  have hfl : ∀ n, hf n ∈ l2TwoForms g := fun n => L2TwoForm.form_mem g (h n)
  have htoL2 : ∀ n, toL2Hilbert g (hf n) (hfl n) = xs n := fun n => by rw [← hh n]; rfl
  -- (d) the transplanted sequence
  let ψ : ℕ → DifferentialForm 𝓘₄ U 2 := fun n => Weyl.formCutoff θ θ.contMDiff (hf n)
  have hψ0 : ∀ n, ∀ x ∉ L₂, ψ n x = 0 := fun n x hx => by
    rw [Weyl.formCutoff_apply, hθ0 x hx, zero_smul]
  choose α hαS hαeq using fun n => exists_pullForm_eq M cU hcU hL₂ hcL₂ (ψ n) (hψ0 n)
  -- (e) the transplanted sequence is Cauchy in `L²`
  have hαC : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k ≥ n₀,
      ∫ y, metricExteriorInnerAt M.gN y ((α n - α k) y) ((α n - α k) y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN ≤ ε := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff.mp hxlim.cauchySeq (Real.sqrt ε)
      (Real.sqrt_pos.mpr hε)
    refine ⟨n₀, fun n hn k hk => ?_⟩
    have hd : ‖h n - h k‖ < Real.sqrt ε := by
      have := hn₀ n hn k hk
      rwa [← hh n, ← hh k, UniformSpace.Completion.dist_eq, dist_eq_norm] at this
    have hnorm : ‖h n - h k‖ ^ 2 = metricFormL2Inner g (hf n - hf k) (hf n - hf k) := by
      rw [← real_inner_self_eq_norm_sq]
      rfl
    have hS := (hαS n).sub M (hαS k)
    have h1 : ∫ y, metricExteriorInnerAt M.gN y ((α n - α k) y) ((α n - α k) y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN =
        metricFormL2Inner g (ψ n - ψ k) (ψ n - ψ k) := by
      rw [← hαeq n, ← hαeq k, ← pullForm_sub M cU hcU,
        metricFormL2Inner_pullForm M cU hcU hcL₂ hS hS]
      rfl
    rw [h1]
    have h2 : metricFormL2Inner g (ψ n - ψ k) (ψ n - ψ k) ≤
        metricFormL2Inner g (hf n - hf k) (hf n - hf k) := by
      refine integral_mono_of_nonneg (Eventually.of_forall (fun x =>
        metricExteriorInnerAt_self_nonneg g x _)) (sub_mem (hfl n) (hfl k))
        (Eventually.of_forall (fun x => ?_))
      have heq : (ψ n - ψ k) x = θ x • (hf n - hf k) x := by
        simp only [DifferentialForm.sub_apply, ψ, Weyl.formCutoff_apply, smul_add, smul_comm (θ x)]
      show metricExteriorInnerAt g x ((ψ n - ψ k) x) ((ψ n - ψ k) x) ≤
        metricExteriorInnerAt g x ((hf n - hf k) x) ((hf n - hf k) x)
      rw [heq, metricExteriorInnerAt_smul_left, mei_smul_right, ← mul_assoc]
      have hθ01 := hθr x
      have hθθ : θ x * θ x ≤ 1 := by nlinarith [hθ01.1, hθ01.2]
      exact mul_le_of_le_one_left (metricExteriorInnerAt_self_nonneg g x _) hθθ
    calc metricFormL2Inner g (ψ n - ψ k) (ψ n - ψ k)
        ≤ metricFormL2Inner g (hf n - hf k) (hf n - hf k) := h2
      _ = ‖h n - h k‖ ^ 2 := hnorm.symm
      _ ≤ ε := ((Real.lt_sqrt (norm_nonneg _)).mp hd).le
  -- (f) the weak equation on the model
  let Ω : Set S4 := imageSet M (interior L₃)
  have hΩo : IsOpen Ω := isOpen_imageSet M isOpen_interior
  let c₀ : S4 := M.Ψ ⟨p, hpV⟩
  have hc₀Ω : c₀ ∈ Ω := ⟨⟨p, hpV⟩, hpL₃, rfl⟩
  let Oo : Opens U := ⟨O₁ ∩ M.W, hO₁o.inter M.isOpen_W⟩
  have hL₃Oo : L₃ ⊆ Oo := fun x hx => hL₂O (hL₃L₂ hx)
  have hOoV : Oo ≤ M.V := fun x hx => M.W_subset hx.2
  have hOo1 : ∀ x ∈ Oo, cU x = 1 := fun x hx => hO₁1 hx.1
  have hweakN : ∀ φ : DifferentialForm 𝓘₄ S4 2, closure {y | φ y ≠ 0} ⊆ Ω →
      Tendsto (fun n => ∫ y, metricExteriorInnerAt M.gN y (α n y)
        (formGen M.gN (metricTwoFormCurvaturePotential M.gN) (fun z => φ z) y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN) atTop (𝓝 0) := by
    intro φ hφΩ
    have hφS : SupportedIn M L₃ φ := supportedIn_of_closure_subset M interior_subset hφΩ
    have hΔS : SupportedIn M L₃ (metricHodgeLaplacianTwoForm M.gN M.oN φ) :=
      supportedIn_of_closure_subset M interior_subset
        ((closure_support_hodgeLap2_subset M.gN M.oN φ).trans hφΩ)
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
    have hΔψ := pullForm_hodgeLaplacianTwoForm M cU hcU hL₃ hL₃Oo hOoV hOo1 hφS
    have hLmem : metricHodgeLaplacianTwoForm g o ψφ ∈ l2TwoForms g :=
      mem_l2TwoForms_of_isCompact g (hψc.of_isClosed_subset isClosed_closure
        (closure_support_hodgeLap2_subset g o ψφ))
    have hzero := Weyl.inner_hodgeLaplacian_eq_zero g o w hco hcl hψc hLmem
    have hseq : ∀ n, ∫ y, metricExteriorInnerAt M.gN y (α n y)
        (formGen M.gN (metricTwoFormCurvaturePotential M.gN) (fun z => φ z) y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN =
        -⟪xs n, toL2Hilbert g _ hLmem⟫ := by
      intro n
      have hpt : ∀ y, metricExteriorInnerAt M.gN y (α n y)
          (formGen M.gN (metricTwoFormCurvaturePotential M.gN) (fun z => φ z) y) =
          -metricExteriorInnerAt M.gN y (α n y) (metricHodgeLaplacianTwoForm M.gN M.oN φ y) := by
        intro y
        rw [metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub, mei_neg_right_ellreg,
          neg_neg]
        rfl
      simp_rw [hpt]
      rw [integral_neg]
      congr 1
      rw [← htoL2 n, inner_toL2Hilbert]
      have h3 : ∫ y, metricExteriorInnerAt M.gN y (α n y) (metricHodgeLaplacianTwoForm M.gN M.oN φ y)
          ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN =
          metricFormL2Inner g (ψ n) (metricHodgeLaplacianTwoForm g o ψφ) := by
        rw [← hαeq n, ← hΔψ, metricFormL2Inner_pullForm M cU hcU hcL₂ (hαS n)
          (hΔS.mono_set M hL₃L₂)]
        rfl
      rw [h3]
      refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
      show metricExteriorInnerAt g x (ψ n x) (metricHodgeLaplacianTwoForm g o ψφ x) =
        metricExteriorInnerAt g x (hf n x) (metricHodgeLaplacianTwoForm g o ψφ x)
      rw [Weyl.formCutoff_apply, metricExteriorInnerAt_smul_left]
      by_cases hx0 : metricHodgeLaplacianTwoForm g o ψφ x = 0
      · rw [hx0, metricExteriorInnerAt_symm g x _ 0, metricExteriorInnerAt_zero_left, mul_zero]
      · have hxL : x ∈ L₃ := hψsub (closure_support_hodgeLap2_subset g o ψφ
          (subset_closure hx0))
        rw [hO₂1 (hL₃O₂ hxL), one_mul]
    have hlim0 : Tendsto (fun n => ⟪xs n, toL2Hilbert g _ hLmem⟫) atTop
        (𝓝 ⟪w, toL2Hilbert g _ hLmem⟫) := hxlim.inner tendsto_const_nhds
    rw [hzero] at hlim0
    have hlim1 := hlim0.neg
    rw [neg_zero] at hlim1
    exact hlim1.congr (fun n => (hseq n).symm)
  -- (g) the closed model
  obtain ⟨U'N, hU'No, hc₀U, vN, hvN⟩ := exists_smooth_rep_closed (E := E4) (M := S4)
    (by simp) M.gN c₀ hΩo hc₀Ω α hαC hweakN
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
  have hAΩ : imageSet M L₄ ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hL₄O₃ hz, rfl⟩
  obtain ⟨K', hK', hAK', hK'Ω⟩ := exists_compact_between hA hΩo hAΩ
  obtain ⟨cN, hcN1, hcN0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘₄ (M := S4)
    (n := (⊤ : ℕ∞)) hA.isClosed hAK'
  let vS : DifferentialForm 𝓘₄ S4 2 := Weyl.formCutoff cN cN.contMDiff vN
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
  refine ⟨V'', hV''o, hpV'', pullForm M cU hcU vS, fun ψt hψc hψV hψl => ?_⟩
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
  -- the left side as a limit
  have hseq : ∀ n, ⟪xs n, toL2Hilbert g ψt hψl⟫ =
      ∫ y, metricExteriorInnerAt M.gN y (α n y) (φ y)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN := by
    intro n
    rw [← htoL2 n, inner_toL2Hilbert]
    have h1 : metricFormL2Inner g (hf n) ψt = metricFormL2Inner g (ψ n) ψt := by
      refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
      show metricExteriorInnerAt g x (hf n x) (ψt x) = metricExteriorInnerAt g x (ψ n x) (ψt x)
      rw [Weyl.formCutoff_apply, metricExteriorInnerAt_smul_left]
      by_cases hx0 : ψt x = 0
      · rw [hx0, metricExteriorInnerAt_symm g x _ 0, metricExteriorInnerAt_zero_left, mul_zero]
      · have hxL : x ∈ L₄ := hCL₄ (subset_closure hx0)
        rw [hO₂1 (hL₃O₂ (interior_subset (hL₄O₃ hxL))), one_mul]
    rw [h1, ← hαeq n, ← hφeq, metricFormL2Inner_pullForm M cU hcU hcL₂ (hαS n) hφS₂]
    rfl
  have hlimw : Tendsto (fun n => ⟪xs n, toL2Hilbert g ψt hψl⟫) atTop
      (𝓝 ⟪w, toL2Hilbert g ψt hψl⟫) := hxlim.inner tendsto_const_nhds
  have hLHS : ⟪w, toL2Hilbert g ψt hψl⟫ = ∫ y, metricExteriorInnerAt M.gN y (vN y) (φ y)
      ∂riemannianVolumeMeasure (I := 𝓘₄) (M := S4) M.gN :=
    tendsto_nhds_unique hlimw (hlimL.congr (fun n => (hseq n).symm))
  rw [hLHS, ← hφeq, metricFormL2Inner_pullForm M cU hcU hcL₂ hvS hφS₂]
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  show metricExteriorInnerAt M.gN y (vN y) (φ y) = metricExteriorInnerAt M.gN y (cN y • vN y) (φ y)
  rw [metricExteriorInnerAt_smul_left]
  by_cases hy0 : φ y = 0
  · rw [hy0, metricExteriorInnerAt_symm M.gN y _ 0, metricExteriorInnerAt_zero_left, mul_zero]
  · have hyA : y ∈ imageSet M L₄ := by
      obtain ⟨z, hz, rfl⟩ := hφsupp (subset_closure hy0)
      exact ⟨z, hCL₄ hz, rfl⟩
    rw [((eventually_nhdsSet_iff_forall.mp hcN1) y hyA).self_of_nhds, one_mul]

/-- **Weyl's lemma for two-forms**: on an oriented Riemannian four-manifold every weakly closed
and coclosed `L²` two-form is (represented by) a smooth `L²` harmonic two-form. -/
theorem weakHarmonicTwoFormsSmooth_ellreg (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) : WeakHarmonicTwoFormsSmooth g o :=
  Weyl.weakHarmonicTwoFormsSmooth_of_local g o
    (fun w hco hcl => locallyRepresented_of_weak g o w hco hcl)

end Transfer

end EllReg

end IndexTheory
