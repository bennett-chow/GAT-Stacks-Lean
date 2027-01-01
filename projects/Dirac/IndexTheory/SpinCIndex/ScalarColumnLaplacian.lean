import IndexTheory.SpinCIndex.ComplexColumnLaplacian
import IndexTheory.SpinCIndex.ConnectionColumnCurvature
import DifferentialGeometry.Geometry.Connection.LocalFrameRegularity

/-! # Scalar identity columns for the original connection Laplacian

The expression below retains the moving tangent directions and the actual
Levi-Civita correction. Its comparison with the original operator is proved
by evaluating the same scalar identity column on every source vector.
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

private theorem scalar_mvfderiv_comp
    (T : F →L[ℝ] G) {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (X : TangentSpace I x) :
    mvfderiv I (fun y => T (f y)) x X = T (mvfderiv I f x X) := by
  have h := (mdifferentiableAt_const (c := T)).mvfderiv_clm_apply hf
  rw [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero] at h
  exact congrArg (fun D => D X) h
end Calculus

section Expression
variable {E H M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedRing A] [NormedAlgebra ℝ A] {ι : Type*} [Fintype ι]

/-- The expanded connection Laplacian on a scalar identity column. `Z` and
`C` retain its actual tangent and connection corrections at the given point. -/
def scalarColumnExpression (ρ : M → ℝ) (e : ι → ∀ y : M, TangentSpace I y)
    (B : ι → M → A) (x : M) (Z : ι → TangentSpace I x) (C : ι → A) : A :=
  ∑ i, ((mvfderiv I (fun y => mvfderiv I ρ y (e i y)) x (e i x)) • 1 +
    ρ x • (mvfderiv I (B i) x (e i x)) +
    (mvfderiv I ρ x (e i x)) • B i x + (mvfderiv I ρ x (e i x)) • B i x +
    ρ x • (B i x * B i x) -
    ((mvfderiv I ρ x (Z i)) • 1 + ρ x • C i))

/-- Neighborhood vanishing of the SAME linear trace removes differentiated
connection terms and every scalar and Levi-Civita correction. -/
theorem trace_scalarColumnExpression (τ : A →L[ℝ] ℝ)
    (ρ : M → ℝ) (e : ι → ∀ y : M, TangentSpace I y)
    (B : ι → M → A) (x : M) (Z : ι → TangentSpace I x) (C : ι → A)
    (hB : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (B i) x)
    (hτone : τ 1 = 0)
    (hτB : ∀ i, (fun y => τ (B i y)) =ᶠ[𝓝 x] fun _ => 0)
    (hτC : ∀ i, τ (C i) = 0) :
    τ (scalarColumnExpression I ρ e B x Z C) = ρ x * ∑ i, τ (B i x * B i x) := by
  have hpoint (i) : τ (B i x) = 0 := (hτB i).eq_of_nhds
  have hd (i) (X : TangentSpace I x) : τ (mvfderiv I (B i) x X) = 0 := by
    have heq : mvfderiv I (fun y => τ (B i y)) x =
        mvfderiv I (fun _ : M => (0 : ℝ)) x := (hτB i).mfderiv_eq
    have h := scalar_mvfderiv_comp τ (hB i) X
    rw [heq, mvfderiv_const, zero_apply] at h
    exact h.symm
  simp only [scalarColumnExpression, map_sum, map_sub, map_add, map_smul,
    hτone, hpoint, hd, hτC, smul_eq_mul, mul_zero, zero_add, add_zero, sub_zero,
    Finset.mul_sum]

/-- Adding the SAME trace-free potential does not alter the first-source
trace. This is an algebraic consequence of the geometric scalar-column
formula; it does not define a source by its desired trace. -/
theorem trace_scalarColumnExpression_sub_potential (τ : A →L[ℝ] ℝ)
    (ρ : M → ℝ) (e : ι → ∀ y : M, TangentSpace I y)
    (B : ι → M → A) (x : M) (Z : ι → TangentSpace I x) (C : ι → A) (K : A)
    (hB : ∀ i, MDifferentiableAt I 𝓘(ℝ, A) (B i) x)
    (hτone : τ 1 = 0)
    (hτB : ∀ i, (fun y => τ (B i y)) =ᶠ[𝓝 x] fun _ => 0)
    (hτC : ∀ i, τ (C i) = 0) (hτK : τ K = 0) :
    τ (scalarColumnExpression I ρ e B x Z C - K * (ρ x • 1)) =
      ρ x * ∑ i, τ (B i x * B i x) := by
  rw [map_sub, trace_scalarColumnExpression I τ ρ e B x Z C hB hτone hτB hτC]
  simp only [mul_smul_comm, mul_one, map_smul, hτK, smul_zero, sub_zero]

end Expression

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

/-- The original geometric Laplacian on each scalar identity column equals
this SAME complex operator expression. All regularity refers to local germs. -/
theorem column_rawBundleConnLap_scalar
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)
    (q : ∀ y, V y ≃ₗᵢ[ℂ] F) {x : M}
    (hq : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    {ρ : M → ℝ} (hρ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 ρ x)
    (hσ : ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, ρ y • (q y).symm ξ⟩ : TotalSpace F V)) x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% (e i)) x)
    (B : Fin (Module.finrank ℝ E) → M → (F →L[ℂ] F))
    (hB : ∀ i, (fun y => (B i y).restrictScalars ℝ) =ᶠ[𝓝 x]
      (fun y => columnConnectionForm cov (realUnitaryCoframe q) y (e i y)))
    (hBdiff : ∀ i, MDifferentiableAt I 𝓘(ℝ, F →L[ℂ] F) (B i) x)
    (hDρ : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => mvfderiv I ρ y (e i y)) x) (ξ : F) :
    q x (rawBundleConnLap g cov (fun y => ρ y • (q y).symm ξ) x) =
      scalarColumnExpression I ρ e B x
        (fun i => LeviCivita g (e i) x (e i x))
        (fun i => complexColumnConnectionForm cov hcomplex q hq.self_of_nhds
          (LeviCivita g (e i) x (e i x))) ξ := by
  let T : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight ξ
  have hρd := hρ.mdifferentiableAt (by norm_num)
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hρ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      (fun _ hy => hy.mdifferentiableAt (by simp))
  have hW : (fun y => q y (ρ y • (q y).symm ξ)) = fun y => ρ y • ξ := by
    funext y
    rw [LinearMapClass.map_smul_of_tower, LinearIsometryEquiv.apply_symm_apply]
  have hD (i) : (fun y => mvfderiv I (fun z => ρ z • ξ) y (e i y)) =ᶠ[𝓝 x]
      fun y => (mvfderiv I ρ y (e i y)) • ξ := by
    filter_upwards [hnear] with y hy
    exact scalar_mvfderiv_comp T hy (e i y)
  have hWdiff : MDifferentiableAt I 𝓘(ℝ, F) (fun y => q y (ρ y • (q y).symm ξ)) x := by
    rw [hW]
    exact hρd.smul mdifferentiableAt_const
  have hDW (i) : MDifferentiableAt I 𝓘(ℝ, F)
      (fun y => mvfderiv I (fun z => q z (ρ z • (q z).symm ξ)) y (e i y)) x := by
    rw [hW]
    exact ((hDρ i).smul mdifferentiableAt_const).congr_of_eventuallyEq (hD i)
  have h := column_rawBundleConnLap_complex g cov hcomplex q hq (hσ ξ) e he heDiff B hB hBdiff hWdiff hDW
  dsimp only at h
  rw [hW] at h
  have hd (X : TangentSpace I x) :
      mvfderiv I (fun y => ρ y • ξ) x X = (mvfderiv I ρ x X) • ξ :=
    scalar_mvfderiv_comp T hρd X
  have hdd (i) : mvfderiv I (fun y => mvfderiv I (fun z => ρ z • ξ) y (e i y)) x (e i x) =
      (mvfderiv I (fun y => mvfderiv I ρ y (e i y)) x (e i x)) • ξ := by
    have heq : mvfderiv I (fun y => mvfderiv I (fun z => ρ z • ξ) y (e i y)) x =
        mvfderiv I (fun y => (mvfderiv I ρ y (e i y)) • ξ) x := (hD i).mfderiv_eq
    rw [heq]
    exact scalar_mvfderiv_comp T (hDρ i) (e i x)
  rw [h]
  simp only [scalarColumnExpression, sum_apply, sub_apply, add_apply, smul_apply,
    one_apply_eq_self, mul_apply_eq_comp, hd, hdd, congrFun hW x, ContinuousLinearMap.map_smul_of_tower]

/-- Local C2 inverse frames, a C2 scalar and C1 tangent fields derive every
coefficient and directional regularity input of the scalar-column formula. -/
theorem column_rawBundleConnLap_scalar_of_frameRegularity
    [IsContMDiffRiemannianBundle I 1 F V]
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcomplex : ∀ (c : ℂ) (σ : ∀ y, V y) {y : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun z => (⟨z, σ z⟩ : TotalSpace F V)) y → cov (c • σ) y = c • cov σ y)
    (q : ∀ y, V y ≃ₗᵢ[ℂ] F) {x : M}
    (hq : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y)
    {ρ : M → ℝ} (hρ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 ρ x)
    (e : Fin (Module.finrank ℝ E) → ∀ y, TangentSpace I y)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heDiff : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% (e i)) x)
    (B : Fin (Module.finrank ℝ E) → M → (F →L[ℂ] F))
    (hB : ∀ i, (fun y => (B i y).restrictScalars ℝ) =ᶠ[𝓝 x]
      (fun y => columnConnectionForm cov (realUnitaryCoframe q) y (e i y)))
    (ξ : F) :
    q x (rawBundleConnLap g cov (fun y => ρ y • (q y).symm ξ) x) =
      scalarColumnExpression I ρ e B x
        (fun i => LeviCivita g (e i) x (e i x))
        (fun i => complexColumnConnectionForm cov hcomplex q
          (fun w => (hq.self_of_nhds w).of_le (by norm_num))
          (LeviCivita g (e i) x (e i x))) ξ := by
  have hq1 : ∀ᶠ y in 𝓝 x, ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun z => (⟨z, (q z).symm w⟩ : TotalSpace F V)) y :=
    hq.mono (fun _ hy w => (hy w).of_le (by norm_num))
  have hσ (w : F) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun y => (⟨y, ρ y • (q y).symm w⟩ : TotalSpace F V)) x :=
    hρ.smul_section (hq.self_of_nhds w)
  have hBdiff (i) : MDifferentiableAt I 𝓘(ℝ, F →L[ℂ] F) (B i) x := by
    have hr := contMDiffAt_columnConnectionForm_vectorField cov (realUnitaryCoframe q) hq (e i) (heDiff i)
    have hb : ContMDiffAt I 𝓘(ℝ, F →L[ℂ] F) 1 (B i) x := by
      apply contMDiffAt_complex_clm_of_pointwise
      intro w
      apply (hr.clm_apply (contMDiffAt_const (c := w))).congr_of_eventuallyEq
      filter_upwards [hB i] with y hy
      exact congrArg (fun T : F →L[ℝ] F => T w) hy
    exact hb.mdifferentiableAt (by norm_num)
  have hDρ (i) : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => mvfderiv I ρ y (e i y)) x :=
    (mvfderiv_apply_contMDiffAt_of_section_one hρ (heDiff i)).mdifferentiableAt (by norm_num)
  exact column_rawBundleConnLap_scalar g cov hcomplex q hq1 hρ hσ e he
    (fun i => (heDiff i).mdifferentiableAt (by norm_num)) B hB hBdiff hDρ ξ

end IndexTheory.SpinCIndex
