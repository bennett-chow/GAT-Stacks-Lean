/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Rigidity
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import RicciFlow.Geometry.Metric.FixedPointFlow

/-! # Determination of a Riemannian isometry and lifting a tangent group

Use Qin's local isometry rigidity theorem on the maps underlying two
diffeomorphisms. The value equality identifies the targets of the two
differentials. At a fixed point these differentials compose in the same
order as the maps. Uniqueness turns individual lifts into a group action.
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.IsometryJet

open FixedPointFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {o : M}

section Cross

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M]
  [IsManifold J ∞ N] in
private theorem transport {p q : N} (h : p = q)
    (A : TangentSpace I o →L[ℝ] TangentSpace J p) :
    (h ▸ A : TangentSpace I o →L[ℝ] TangentSpace J q) = A := by
  subst q
  rfl

-- BEGIN READER determined
theorem determined [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M]
    [T2Space N] [BoundarylessManifold J N]
    {k : SmoothRiemannianMetric J N} {f u : M ≃ₘ⟮I, J⟯ N}
    (hf : Diffeomorph.pullbackMetricCross k f = g)
    (hu : Diffeomorph.pullbackMetricCross k u = g)
    (value : f o = u o)
    (first : (value ▸ mfderiv I J f o :
      TangentSpace I o →L[ℝ] TangentSpace J (u o)) = mfderiv I J u o) :
    f = u := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have metric (v : M ≃ₘ⟮I, J⟯ N) (hv : Diffeomorph.pullbackMetricCross k v = g)
      (x : M) (a b : TangentSpace I x) :
      g.inner x a b = k.inner (v x) (mfderiv I J v x a) (mfderiv I J v x b) := by
    rw [← hv, Diffeomorph.pullbackMetricCross_inner]
  have eq := localIso_rigid g k f.isLocalDiffeomorph u.isLocalDiffeomorph
    (metric f hf) (metric u hu) o value ((transport value (mfderiv I J f o)).symm.trans first)
  exact Diffeomorph.ext (congrFun eq)
-- END READER determined

end Cross

variable {f u : M ≃ₘ⟮I, I⟯ M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem raw (f : M ≃ₘ⟮I, I⟯ M) (p : f o = o) :
    differential f p = mfderiv I I f o := by
  unfold differential
  generalize mfderiv I I f o = A
  generalize f o = y at *
  subst y
  rfl

-- BEGIN READER fixed_point
theorem fixed_point [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]
    [PreconnectedSpace M] (hf : Diffeomorph.pullbackMetric g f = g)
    (hu : Diffeomorph.pullbackMetric g u = g) (p : f o = o) (q : u o = o)
    (first : differential f p = differential u q) : f = u := by
  apply determined (k := g) (g := g) _ _ (p.trans q.symm)
  · rw [transport]
    exact (raw f p).symm.trans (first.trans (raw u q))
  · rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric, hf]
  · rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric, hu]
-- END READER fixed_point

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
-- BEGIN READER differential_trans
theorem differential_trans (p : f o = o) (q : u o = o) :
    differential (u.trans f) ((congrArg f q).trans p) =
      (differential f p).comp (differential u q) := by
  refine (raw (u.trans f) _).trans ?_
  rw [raw f, raw u, Diffeomorph.coe_trans, mfderiv_comp o
    (f.contMDiff.mdifferentiable (by simp) _) (u.contMDiff.mdifferentiable (by simp) _)]
  ext v
  exact congrArg (fun y => (mfderiv I I f y (mfderiv I I u o v) : E)) q
-- END READER differential_trans

variable [T2Space M]

/-- The permutations are induced by global isometries fixing the marked
point, with differential exactly the given tangent transformation. -/
def Lifts (g : SmoothRiemannianMetric I M) (o : M)
    {S : Subgroup (TangentSpace I o ≃ₗ[ℝ] TangentSpace I o)}
    (ρ : S →* Equiv.Perm M) : Prop :=
  ∀ Q : S, ∃ f : M ≃ₘ⟮I, I⟯ M, f.toEquiv = ρ Q ∧
    Diffeomorph.pullbackMetric g f = g ∧
    ∃ h : f o = o, differential f h = LinearMap.toContinuousLinearMap Q.val.toLinearMap

variable {S : Subgroup (TangentSpace I o ≃ₗ[ℝ] TangentSpace I o)}

-- BEGIN READER faithful
theorem faithful {ρ : S →* Equiv.Perm M} (lift : Lifts g o ρ) : Function.Injective ρ := by
  intro Q R e
  obtain ⟨f, hf, _, p, df⟩ := lift Q
  obtain ⟨u, hu, _, q, du⟩ := lift R
  have h : f = u := Diffeomorph.toEquiv_injective ((hf.trans e).trans hu.symm)
  subst u
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact DFunLike.congr_fun (df.symm.trans du) v
-- END READER faithful

variable [I.Boundaryless] [BoundarylessManifold I M] [PreconnectedSpace M]

-- BEGIN READER lift_group
theorem lift_group (exists_map : ∀ Q : S, ∃ f : M ≃ₘ⟮I, I⟯ M,
    Diffeomorph.pullbackMetric g f = g ∧
    ∃ h : f o = o, differential f h = LinearMap.toContinuousLinearMap Q.val.toLinearMap) :
    ∃! ρ : S →* Equiv.Perm M, Lifts g o ρ := by
  choose F iso fix diff using exists_map
  have unit : F 1 = Diffeomorph.refl I M ∞ := by
    apply fixed_point (iso 1) (Diffeomorph.pullbackMetric_refl g) (fix 1) rfl
    rw [diff]
    refine Eq.trans ?_ (raw (Diffeomorph.refl I M ∞) (o := o) rfl).symm
    change _ = mfderiv I I (id : M → M) o
    rw [mfderiv_id]
    rfl
  have mul (Q R : S) : F (Q * R) = (F R).trans (F Q) := by
    have metric : Diffeomorph.pullbackMetric g ((F R).trans (F Q)) = g := by
      rw [← Diffeomorph.pullbackMetric_trans, iso, iso]
    apply fixed_point (iso _) metric (fix _) ((congrArg (F Q) (fix R)).trans (fix Q))
    rw [diff, differential_trans (fix Q) (fix R), diff, diff]
    rfl
  let ρ : S →* Equiv.Perm M :=
    { toFun := fun Q => (F Q).toEquiv
      map_one' := by rw [unit]; rfl
      map_mul' := fun Q R => by rw [mul]; rfl }
  refine ⟨ρ, fun Q => ⟨F Q, rfl, iso Q, fix Q, diff Q⟩, ?_⟩
  intro σ hσ
  apply MonoidHom.ext
  intro Q
  obtain ⟨u, hu, metric, q, du⟩ := hσ Q
  have h := fixed_point metric (iso Q) q (fix Q) (du.trans (diff Q).symm)
  exact hu.symm.trans (congrArg Diffeomorph.toEquiv h)
-- END READER lift_group

end RicciFlow.Geometry.IsometryJet
