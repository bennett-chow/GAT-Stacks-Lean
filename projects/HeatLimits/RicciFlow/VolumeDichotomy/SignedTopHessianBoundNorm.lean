/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundSlots
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundMetric
import RicciFlow.VolumeDichotomy.SectionalEvolutionFrameCharts

/-! # Intrinsic Hessian norm from actual tensor jets and a top-field first jet -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The full physical Hessian has at most four times its uniform unit-component
bound. The data concern the original tensor A and only the first jet of n. -/
theorem unit_eigenvalue_covariant_hessian_norm_bound
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (B : Tensor0SField (I := I) (M := M) ∞ 1)
    (n : SmoothTangentField (I := I) (M := M)) (w : C^∞⟮I, M; ℝ⟯) (x : M)
    (hB : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y, B y ![V] = mvfderiv I w y V)
    (hunit : ∀ᶠ y in 𝓝 x, g.inner y (n y) (n y) = 1)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ U V : TangentSpace I y, A y ![U,V] = A y ![V,U])
    (heigen : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      A y ![V,n y] = w y * g.inner y V (n y))
    {A₁ A₂ N : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hN : 0 ≤ N)
    (hjet₁ : Real.sqrt (normSq0S g x 3 (metricNabla0S g A x)) ≤ A₁)
    (hjet₂ : Real.sqrt (normSq0S g x 4 (metricNabla0S g (metricNabla0S g A) x)) ≤ A₂)
    (hnD : ∀ D : TangentSpace I x, g.inner x D D = 1 →
      tangentMetricNorm g x (metricCov g (fun y => n y) x D) ≤ N) :
    Real.sqrt (normSq0S g x 2 (metricNabla0S g B x)) ≤ 4*(A₂+2*A₁*N) := by
  have hn := hunit.self_of_nhds
  have hcomp (X Y : SmoothTangentField (I := I) (M := M))
      (hX : g.inner x (X x) (X x) = 1) (hY : g.inner x (Y x) (Y x) = 1) :
      |metricNabla0S g B x ![X x,Y x]| ≤ A₂+2*A₁*N := by
    have h₀ := abs_apply_le_norm0S g x 4 (metricNabla0S g (metricNabla0S g A) x)
      ![X x,Y x,n x,n x]
    have hu₀ (i : Fin 4) : g.inner x (![X x,Y x,n x,n x] i) (![X x,Y x,n x,n x] i) = 1 := by
      fin_cases i <;> assumption
    simp only [hu₀,Real.sqrt_one,Finset.prod_const_one,mul_one] at h₀
    have h₁ := abs_apply_le_norm0S g x 3 (metricNabla0S g A x)
      ![Y x,metricCov g (fun y => n y) x (X x),n x]
    have h₂ := abs_apply_le_norm0S g x 3 (metricNabla0S g A x)
      ![Y x,n x,metricCov g (fun y => n y) x (X x)]
    have h₁' :
        |metricNabla0S g A x ![Y x,metricCov g (fun y => n y) x (X x),n x]| ≤
          Real.sqrt (normSq0S g x 3 (metricNabla0S g A x)) *
            Real.sqrt (g.inner x (metricCov g (fun y => n y) x (X x))
              (metricCov g (fun y => n y) x (X x))) := by
      simpa [Fin.prod_univ_three,hY,hn] using h₁
    have h₂' :
        |metricNabla0S g A x ![Y x,n x,metricCov g (fun y => n y) x (X x)]| ≤
          Real.sqrt (normSq0S g x 3 (metricNabla0S g A x)) *
            Real.sqrt (g.inner x (metricCov g (fun y => n y) x (X x))
              (metricCov g (fun y => n y) x (X x))) := by
      simpa [Fin.prod_univ_three,hY,hn] using h₂
    have hD := hnD (X x) hX
    change Real.sqrt (g.inner x (metricCov g (fun y => n y) x (X x))
      (metricCov g (fun y => n y) x (X x))) ≤ N at hD
    have hm := mul_le_mul hjet₁ hD (Real.sqrt_nonneg _) hA₁
    rw [unit_eigenvalue_covariant_hessian_identity g A B n X Y w x hB hunit hsym heigen]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith [h₀.trans hjet₂,h₁'.trans hm,h₂'.trans hm])
  obtain ⟨b,_,ho⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x) hdim (n x) hn
  change ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 at ho
  let F : Fin 4 → SmoothTangentField (I := I) (M := M) := fun i =>
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (b i)).choose
  have hF i : F i x = b i :=
    (ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (b i)).choose_spec
  have hu i : g.inner x (F i x) (F i x) = 1 := by rw [hF]; simpa using ho i i
  have hi := metricInverseInBasis_of_orthonormal g b ho
  have hb := sqrt_normSq0S_le_card_of_component_bound g x 2 b hi
    (metricNabla0S g B x) (A₂+2*A₁*N) (by positivity) (fun slots => by
      have hs : (fun i : Fin 2 => b (slots i)) = ![F (slots 0) x,F (slots 1) x] := by
        funext i
        fin_cases i <;> simp [hF]
      change |metricNabla0S g B x (fun i => b (slots i))| ≤ _
      rw [hs]
      exact hcomp _ _ (hu _) (hu _))
  norm_num only [Fintype.card_fun,Fintype.card_fin,Nat.cast_ofNat] at hb
  exact hb

end RicciFlow.VolumeDichotomy
