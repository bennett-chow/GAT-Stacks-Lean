/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingJetComponents
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.CovariantJetBounds

/-! # Covariant derivative components in a family of Euclidean metric charts -/

noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
local notation "Cov" => Tensor0SField (I := I₄) (M := Cart) ∞

/-- Continuous bilinear form of a metric on the fixed Euclidean space. -/
def euclideanGram (g : Metric₄) (x : Cart) : CartesianBilinear :=
  tangentBilinearFormToModel x (g.inner x)

theorem euclideanGram_invertible (g : Metric₄) (x : Cart) : (euclideanGram g x).IsInvertible := by
  have hinj : Function.Injective (euclideanGram g x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    have h := g.pos x v hn
    change 0 < euclideanGram g x v v at h
    simp [hv] at h
  let e := (euclideanGram g x).toLinearMap.linearEquivOfInjective hinj
    (InnerProductSpace.toDual ℝ Cart).toLinearEquiv.finrank_eq
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

theorem euclideanGram_connection (g : Metric₄) (x v w : Cart) :
    (LeviCivita g) (fun _ : Cart => w) x v = coordinateConnection (euclideanGram g) v w x := by
  apply ((euclideanGram_invertible g x).inverse_apply_eq.mpr _).symm
  ext z
  exact (DFunLike.congr_fun (koszulPair_apply (fderiv ℝ (euclideanGram g) x) v w) z).trans
    (DFunLike.congr_fun (const_flat_eq_nhds g (euclideanGram g) (Filter.EventuallyEq.rfl)
      ((contDiff_metric_inner g).contDiffAt.differentiableAt (by simp)) v w) z).symm

/-- The geometric `k`-th covariant derivative, tested in fixed Euclidean slots. -/
def modelCovComponent (g : Metric₄) {r : ℕ} (A : Cov r) (k : ℕ)
    (v : Fin (r + k) → Cart) (x : Cart) : ℝ := iterCov g r A k x (fun j => v j)

theorem modelCovComponent_smooth (g : Metric₄) {r : ℕ} (A : Cov r) (k : ℕ)
    (v : Fin (r + k) → Cart) (x : Cart) : ContDiffAt ℝ ∞ (modelCovComponent g A k v) x :=
  (tensor0SField_eval_smooth_slots_contMDiffAt (iterCov g r A k)
    (fun j => constantModelVectorFieldSection (v j)) x).contDiffAt

/-- Differentiation in Cartesian slots raises the covariant order and introduces
one Levi-Civita term for each tensor slot. -/
theorem fderiv_modelCovComponent (g : Metric₄) {r : ℕ} (A : Cov r) (k : ℕ)
    (v : Fin (r + k) → Cart) (x w : Cart) :
    fderiv ℝ (modelCovComponent g A k v) x w = modelCovComponent g A (k + 1) (Fin.cons w v) x +
      ∑ j, modelCovComponent g A k (Function.update v j (coordinateConnection (euclideanGram g)
        w (v j) x)) x := by
  have he := covStep_eval_smooth_slots g (r + k) (iterCov g r A k)
    (constantModelVectorFieldSection w) (fun j => constantModelVectorFieldSection (v j)) x
  change modelCovComponent g A (k + 1) (Fin.cons w v) x =
    mvfderiv I₄ (modelCovComponent g A k v) x w -
      ∑ j, modelCovComponent g A k (Function.update v j ((LeviCivita g)
        (fun _ : Cart => v j) x w)) x at he
  have hd (u : Cart → ℝ) : mvfderiv I₄ u x = fderiv ℝ u x := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hd] at he
  apply (eq_add_of_sub_eq he.symm).trans
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [euclideanGram_connection]

variable {ι : Type*} {L : Filter ι} {p : ι → Cart}

/-- An intrinsic bound for a given covariant derivative and an upper metric bound
uniformly control each coordinate value of that derivative. -/
theorem modelCovComponent_value {g : ι → Metric₄} {r : ℕ} (A : ι → Cov r) (k : ℕ)
    (v : Fin (r + k) → Cart) {D B : ℝ}
    (hG : ∀ᶠ i in L, ∀ w : Cart, (g i).inner (p i) w w ≤ D * ‖w‖ ^ 2)
    (hA : ∀ᶠ i in L, Real.sqrt (normSq0S (g i) (p i) (r + k)
        (iterCov (g i) r (A i) k (p i))) ≤ B) :
    MovingJetBound L p 0 (fun i => modelCovComponent (g i) (A i) k v) := by
  apply MovingJetBound.zero_iff.mpr
  refine ⟨B * ∏ j, √(D * ‖v j‖^2), ?_⟩
  filter_upwards [hG,hA] with i hi hAi
  obtain ⟨e,he⟩ := exists_orthonormal_basis (g i) (p i)
  let W := iterCov (g i) r (A i) k (p i)
  have hb := abs_apply_le_sqrt_normSq0S (g i) (p i) (r + k) e he W (fun j => v j)
  change |W (fun j => v j)| ≤ _
  apply hb.trans
  apply mul_le_mul hAi _ (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    ((Real.sqrt_nonneg _).trans hAi)
  exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
    (fun j _ => Real.sqrt_le_sqrt (hi (v j)))

end BryantLaw
