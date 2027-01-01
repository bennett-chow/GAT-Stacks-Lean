/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundNormalProduct
import RicciFlow.VolumeDichotomy.SignedTopHessianBoundNormalRadial
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundNorm

/-! # Full second normal-covector norm from the actual normalized gradient jet -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A complete physical second-jet estimate. The normalized field has no
postulated second derivative bound: it follows from its unit constraint and
its actual product relation to the unnormalized covector. -/
theorem normalized_unit_covector_second_norm_bound
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (r : C^∞⟮I, M; ℝ⟯) (α : Tensor0SField (I := I) (M := M) ∞ 1)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (hunit : (fun y => g.inner y (ν y) (ν y)) =ᶠ[𝓝 x] fun _ => 1)
    (he : ∀ᶠ y in 𝓝 x, ∀ V : TangentSpace I y,
      α y ![V] = r y * partialEval0SField (metricTensorField g) ν y ![V])
    (hr : 1 ≤ r x) {R H N : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) (hN : 0 ≤ N)
    (hα : Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricNabla0S g α) x)) ≤ R)
    (hdr : ∀ V : TangentSpace I x, g.inner x V V = 1 → |mvfderiv I r x V| ≤ H)
    (hν : ∀ V : TangentSpace I x, g.inner x V V = 1 →
      tangentMetricNorm g x (metricCov g (fun y => ν y) x V) ≤ N) :
    Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricNabla0S g
      (partialEval0SField (metricTensorField g) ν)) x)) ≤ 8*(R+2*H*N+N^2) := by
  classical
  let β := partialEval0SField (metricTensorField g) ν
  obtain ⟨b,hb,ho⟩ := exists_metric_basis_with_first (sectionalPointMetricData g x)
    hdim (ν x) hunit.self_of_nhds
  change ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 at ho
  have hu (i : Fin 4) : g.inner x (b i) (b i) = 1 := by simpa using ho i i
  have hi := metricInverseInBasis_of_orthonormal g b ho
  have hβ (i j : Fin 4) : |metricNabla0S g β x ![b i,b j]| ≤ N := by
    rw [metricNabla_lowered_field_apply]
    have hh := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
      (metricCov g (fun y => ν y) x (b i)) (b j)
    have hh' : |g.inner x (metricCov g (fun y => ν y) x (b i)) (b j)| ≤
        tangentMetricNorm g x (metricCov g (fun y => ν y) x (b i)) := by
      simpa only [hu,Real.sqrt_one,mul_one,tangentMetricNorm] using hh
    exact hh'.trans (hν _ (hu i))
  have hc (i j k : Fin 4) :
      |metricNabla0S g (metricNabla0S g β) x ![b i,b j,b k]| ≤ R+2*H*N+N^2 := by
    obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (b i)
    obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (b j)
    by_cases hk : k = 0
    · subst k
      rw [hb]
      have hh := unit_normal_second_covector_radial g ν X Y x hunit
      rw [hX,hY] at hh
      rw [hh,abs_neg]
      have hh' := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x
        (metricCov g (fun y => ν y) x (b j)) (metricCov g (fun y => ν y) x (b i))
      change |g.inner x _ _| ≤ tangentMetricNorm g x _ * tangentMetricNorm g x _ at hh'
      exact hh'.trans ((mul_le_mul (hν _ (hu j)) (hν _ (hu i))
        (Real.sqrt_nonneg _) hN).trans (by nlinarith))
    · obtain ⟨Z,hZ⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
        (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (b k)
      have hz : β x ![Z x] = 0 := by
        rw [lowered_field_covector_apply,hZ,← hb,ho]
        simp [Ne.symm hk]
      have hh := normalized_covector_second_horizontal_product g r α β X Y Z x he hz
      rw [hX,hY,hZ] at hh
      have ha := (abs_apply_le_norm0S g x 3
        (metricNabla0S g (metricNabla0S g α) x) ![b i,b j,b k])
      have hau (a : Fin 3) :
          g.inner x (![b i,b j,b k] a) (![b i,b j,b k] a) = 1 := by
        fin_cases a <;> exact hu _
      simp only [hau,Real.sqrt_one,Finset.prod_const_one,mul_one] at ha
      have hA := ha.trans hα
      have hp := mul_le_mul (hdr _ (hu i)) (hβ j k) (abs_nonneg _) hH
      have hq := mul_le_mul (hdr _ (hu j)) (hβ i k) (abs_nonneg _) hH
      rw [← abs_mul] at hp hq
      have ht := abs_sub (metricNabla0S g (metricNabla0S g α) x ![b i,b j,b k])
        (mvfderiv I r x (b i) * metricNabla0S g β x ![b j,b k] +
          mvfderiv I r x (b j) * metricNabla0S g β x ![b i,b k])
      have ht' := abs_add_le (mvfderiv I r x (b i) * metricNabla0S g β x ![b j,b k])
        (mvfderiv I r x (b j) * metricNabla0S g β x ![b i,b k])
      have heq : metricNabla0S g (metricNabla0S g α) x ![b i,b j,b k] -
          (mvfderiv I r x (b i) * metricNabla0S g β x ![b j,b k] +
            mvfderiv I r x (b j) * metricNabla0S g β x ![b i,b k]) =
          r x * metricNabla0S g (metricNabla0S g β) x ![b i,b j,b k] := by linarith only [hh]
      rw [heq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ r x)] at ht
      have hs := abs_nonneg (metricNabla0S g (metricNabla0S g β) x ![b i,b j,b k])
      nlinarith
  have hn := sqrt_normSq0S_le_card_of_component_bound g x 3 b hi
    (metricNabla0S g (metricNabla0S g β) x) (R+2*H*N+N^2) (by positivity)
    (fun slots => by
      have hs : (fun a : Fin 3 => b (slots a)) = ![b (slots 0),b (slots 1),b (slots 2)] := by
        funext a; fin_cases a <;> rfl
      change |metricNabla0S g (metricNabla0S g β) x (fun a => b (slots a))| ≤ _
      rw [hs]
      exact hc _ _ _)
  norm_num only [Fintype.card_fun,Fintype.card_fin,Nat.cast_ofNat] at hn
  exact hn

end RicciFlow.VolumeDichotomy
