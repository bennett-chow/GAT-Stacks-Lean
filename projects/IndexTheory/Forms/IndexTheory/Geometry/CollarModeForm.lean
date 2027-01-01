import IndexTheory.Geometry.CollarDiracSquare

/-!
# Mode forms on a product collar

Forms in the positive signature complex whose slices are `f(s) ξ` for a `B`-eigenform `ξ`;
the square of the signature operator acts on them by `-f'' + λ² f`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Mode forms on the product collar (APS step A2.4, heat equation)

For a smooth function `f` of the collar time and Y-forms `ξ = (ξ₀, ξ₁, ξ₂, ξ₃)`, the element
`modeForm f ξ = w + τ w ∈ Ω⁺`, `w = (f ξ₀, f ξ₁, f ξ₂, -f ξ₃, 0)` (lifted), has slices `f(s) ξ`. -/

namespace Collar

section CollarModeForm
open Set

private theorem pm_contMDiff_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}
    (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (α : DifferentialForm I M k) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) x (F x • α x)) := by
  intro x₀
  let e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ (Bundle.Trivial M ℝ)) x₀
  rw [Bundle.Trivialization.contMDiffAt_section_iff e hx₀]
  have hs' : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞ (fun x => (e ⟨x, α x⟩).2) x₀ :=
    (Bundle.Trivialization.contMDiffAt_section_iff e hx₀).mp (α.contMDiff_toFun x₀)
  refine ((hF x₀).smul hs').congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx₀)
    (fun x hx => (e.linear ℝ hx).map_smul (F x) (α x))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- A form on the collar multiplied by a smooth function `f(s)` of the collar time. -/
def timeScale (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k :=
  ⟨fun p => f p.2 • w p, pm_contMDiff_scale (fun p : Y × ℝ => f p.2)
    (hf.contMDiff.comp contMDiff_snd) w⟩

theorem timeScale_apply (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (p : Y × ℝ) :
    timeScale f hf w p = f p.2 • w p := rfl

theorem slice_timeScale (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (s : ℝ) :
    slice s (timeScale f hf w) = f s • slice s w := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [slice_apply_apply, DifferentialForm.smul_apply, ContinuousAlternatingMap.smul_apply,
    slice_apply_apply]
  rfl

theorem normal_timeScale (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (k + 1)) :
    normal (timeScale f hf w) = timeScale f hf (normal w) := by
  apply ContMDiffSection.ext
  intro p
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [normal_apply, timeScale_apply, timeScale_apply, normal_apply]
  rfl

private theorem pm_slice_normal_lift (t : ℝ) {k : ℕ} (a : DifferentialForm (𝓡 3) Y (k + 1)) :
    slice t (normal (lift a)) = 0 := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [slice_apply_apply, normal_apply]
  change (lift a (y, t)) (Matrix.vecCons ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))
    (fun i => ((v i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)))) = 0
  simp only [lift, DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply ContinuousAlternatingMap.map_coord_zero _ 0
  have hf : ∀ z : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((y, t) : Y × ℝ),
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) Prod.fst (y, t) z = z.1 := fun z => by
    rw [mfderiv_fst]
    rfl
  exact hf _

private theorem pm_slice_normal_scale_lift (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (s : ℝ) {k : ℕ}
    (α : DifferentialForm (𝓡 3) Y (k + 1)) :
    slice s (normal (timeScale f hf (lift α))) = 0 := by
  rw [normal_timeScale, slice_timeScale, pm_slice_normal_lift, smul_zero]

variable [T2Space Y] (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)

/-- **The collar mode form** `w + τ w ∈ Ω⁺` with tangential slices `f(s) ξ`. -/
def modeForm (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  (timeScale f hf (lift ξ.1), timeScale f hf (lift ξ.2.1), timeScale f hf (lift ξ.2.2.1),
      -timeScale f hf (lift ξ.2.2.2), 0) +
    (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).tau
      (timeScale f hf (lift ξ.1), timeScale f hf (lift ξ.2.1), timeScale f hf (lift ξ.2.2.1),
        -timeScale f hf (lift ξ.2.2.2), 0)

theorem modeForm_mem_plus (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) :
    modeForm h o f hf ξ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).plus := by
  rw [StarComplex4.Data.mem_plus, modeForm, map_add, StarComplex4.Data.tau_tau, add_comm]

theorem slicesMode_modeForm (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3) :
    SlicesMode (modeForm h o f hf ξ) f ξ := by
  intro s
  refine ⟨?_, ?_, ?_, ?_⟩
  · show slice s (timeScale f hf (lift ξ.1) +
      -metricHodgeStarFourForm (productMetric h) (timeFirstOrientation h o) 0) = f s • ξ.1
    rw [map_zero, neg_zero, add_zero, slice_timeScale, slice_lift]
  · show slice s (timeScale f hf (lift ξ.2.1) +
      metricHodgeStarThreeForm (productMetric h) (timeFirstOrientation h o)
        (-timeScale f hf (lift ξ.2.2.2))) = f s • ξ.2.1
    rw [slice_add, slice_timeScale, slice_lift, slice_hodgeStarThreeForm_product, normal_neg,
      slice_neg, pm_slice_normal_scale_lift, neg_zero, map_zero, add_zero]
  · show slice s (timeScale f hf (lift ξ.2.2.1) +
      metricHodgeStarTwoForm (productMetric h) (timeFirstOrientation h o)
        (timeScale f hf (lift ξ.2.2.1))) = f s • ξ.2.2.1
    rw [slice_add, slice_timeScale, slice_lift, slice_hodgeStarTwoForm_product,
      pm_slice_normal_scale_lift, map_zero, add_zero]
  · show -slice s (-timeScale f hf (lift ξ.2.2.2) +
      -metricHodgeStarOneForm (productMetric h) (timeFirstOrientation h o)
        (timeScale f hf (lift ξ.2.1))) = f s • ξ.2.2.2
    rw [slice_add, slice_neg, slice_neg, slice_timeScale, slice_lift,
      slice_hodgeStarOneForm_product, pm_slice_normal_scale_lift, map_zero, neg_zero, add_zero,
      neg_neg]

/-- **`D²` of a collar mode form**: for `Bξ = λξ` and smooth `f`,
`D² (modeForm f ξ) = modeForm (-f'' + λ² f) ξ`. -/
theorem dirac_dirac_modeForm {ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
      DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3} {lam : ℝ}
    (hξ : IsBEigen h o ξ lam) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    (signatureComplex4 (productMetric h) (timeFirstOrientation h o)).dirac
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h o)).dirac
        (modeForm h o f hf ξ)) =
      modeForm h o (fun s => -deriv (deriv f) s + lam ^ 2 * f s)
        (((hf.iterate_deriv 2 : ContDiff ℝ ∞ (deriv (deriv f))).neg).add
          (contDiff_const.mul hf)) ξ := by
  set C := signatureComplex4 (productMetric h) (timeFirstOrientation h o)
  have hd1 : ∀ s, HasDerivAt f (deriv f s) s := fun s =>
    (hf.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd2 : ∀ s, HasDerivAt (deriv f) (deriv (deriv f) s) s := fun s =>
    ((hf.iterate_deriv 1 : ContDiff ℝ ∞ (deriv f)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hφ := modeForm_mem_plus h o f hf ξ
  have key := slicesMode_dirac_dirac h o hφ hξ hd1 hd2 (slicesMode_modeForm h o f hf ξ)
  exact eq_of_slicesMode h o (C.dirac_mem_plus (C.dirac_mem_minus hφ)) (modeForm_mem_plus h o _ _ ξ)
    key (slicesMode_modeForm h o _ _ ξ)

end CollarModeForm

end Collar

end IndexTheory
