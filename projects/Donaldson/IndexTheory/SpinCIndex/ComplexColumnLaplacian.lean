import IndexTheory.SpinCIndex.ConnectionColumnLaplacian
import IndexTheory.SpinCIndex.ComplexOperatorRegularity

/-! # The original connection Laplacian with complex column coefficients

Only the scalar presentation of the SAME original column coefficients changes.
The geometric operator, tangent contraction and Levi-Civita correction are
retained. All comparison equalities and regularity refer to actual local germs.
-/
noncomputable section
open Bundle DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex

section Calculus
variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem mvfderiv_clm_comp_apply
    (T : F →L[ℝ] G) {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => T (f y)) x X = T (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := T)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h
end Calculus

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)
private local instance : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F

/-- The actual output-column formula, with genuine complex coefficient fields
whose scalar restrictions agree with the original coefficients on a germ.
The same intrinsic Hessian contraction and Levi-Civita correction remain. -/
theorem column_rawBundleConnLap_complex
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)
    (q : ∀ y, V y ≃ₗᵢ[ℂ] F) {x : M}
    (hq : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    {σ : ∀ y, V y}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace F V)) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x)
    (B : Fin (Module.finrank ℝ E) → M → (F →L[ℂ] F))
    (hB : ∀ i, (fun y => (B i y).restrictScalars ℝ) =ᶠ[𝓝 x]
      (fun y => columnConnectionForm cov (realUnitaryCoframe q) y (e i y)))
    (hBdiff : ∀ i, MDifferentiableAt I 𝓘(ℝ, F →L[ℂ] F) (B i) x)
    (hW : MDifferentiableAt I 𝓘(ℝ, F) (fun y => q y (σ y)) x)
    (hDW : ∀ i, MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => mvfderiv I (fun z => q z (σ z)) y (e i y)) x) :
    let W := fun y => q y (σ y)
    let C := complexColumnConnectionForm cov hcomplex q hq.self_of_nhds
    q x (rawBundleConnLap g cov σ x) = ∑ i,
      (mvfderiv I (fun y => mvfderiv I W y (e i y)) x (e i x) +
        (mvfderiv I (B i) x (e i x)) (W x) +
        B i x (mvfderiv I W x (e i x)) + B i x (mvfderiv I W x (e i x)) +
        B i x (B i x (W x)) -
        (mvfderiv I W x (LeviCivita g (e i) x (e i x)) +
          C (LeviCivita g (e i) x (e i x)) (W x))) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ
  have ha (i) : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F)
      (fun y => columnConnectionForm cov (realUnitaryCoframe q) y (e i y)) x := by
    have hr : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) (fun y => R (B i y)) x :=
      ((R.contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero).comp x (hBdiff i)
    exact hr.congr_of_eventuallyEq (hB i).symm
  have hd (i) (X : TangentSpace I x) (ξ : F) :
      mvfderiv I (fun y => columnConnectionForm cov (realUnitaryCoframe q) y (e i y)) x X ξ =
        mvfderiv I (B i) x X ξ := by
    have hr := mvfderiv_clm_comp_apply R (hBdiff i) X
    have ht : mvfderiv I (fun y => R (B i y)) x =
        mvfderiv I (fun y => columnConnectionForm cov (realUnitaryCoframe q) y (e i y)) x := (hB i).mfderiv_eq
    rw [ht] at hr
    exact congrArg (fun T : F →L[ℝ] F => T ξ) hr
  have h := column_rawBundleConnLap g cov (realUnitaryCoframe q) hq hσ e he heDiff hW ha hDW
  dsimp only at h ⊢
  have hqr (y : M) (ξ : V y) : realUnitaryCoframe q y ξ = q y ξ := rfl
  simp only [hqr] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, ← (hB i).eq_of_nhds]
  rfl

end IndexTheory.SpinCIndex
