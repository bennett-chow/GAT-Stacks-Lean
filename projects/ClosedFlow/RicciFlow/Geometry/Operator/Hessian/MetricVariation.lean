/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.MetricDerivative
import DifferentialGeometry.Tensor.RSTensor.OutputLowering
import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import RicciFlow.Geometry.Operator.IntrinsicHessian
import RicciFlow.Geometry.Operator.Hessian.FamilyRegularity

/-!
# The time derivative of the Hessian under a metric variation

Let `g(s)` be a family of Riemannian metrics with `∂_s g = h` at `s = t`, and `u(s)` a jointly
smooth family of functions with `∂_s u = u̇` at `s = t`. In a chart, `∇²u = ∂²u - Γ ∂u`, so at
every point `x`

`∂_s (∇²_{g(s)} u(s))(v, w) = (∇²_{g(t)} u̇)(v, w) - du(t)(Γ̇(w, v))`,

where `Γ̇ = leviCivitaVariation g t x` is the derivative of the Levi-Civita connection.

* `HessianMetricVariationStatement`: this formula, as a statement.
-/

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.HessianEvolution

universe u uE

/-- **The Hessian time derivative under a metric variation.** For a metric family `g` with
`∂_s g = h` at `s = t` (jointly `C²` in time and space at `t`), and a family `u` jointly smooth
on an open time set `J ∋ t` with `∂_s u = u̇` at `t`, the Hessian satisfies
`∂_s ∇²_{g(s)} u(s) = ∇²_{g(t)} u̇ - du(t) ∘ Γ̇` at `s = t`, at every point and on every pair of
slots. -/
def HessianMetricVariationStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : Tensor0SField (𝕜 := ℝ) (I := 𝓘(ℝ, E)) (M := M) (n := ∞) 2) (t : ℝ),
    (∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t) →
    (∀ (Y Z : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E))) (x : M),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x)) →
    ∀ (J : Set ℝ), IsOpen J → t ∈ J →
    ∀ (u : ℝ → M → ℝ) (ut : M → ℝ),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (J ×ˢ univ) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ut →
      (∀ y, HasDerivAt (fun s => u s y) (ut y) t) →
      ∀ (x : M) (V : Fin 2 → TangentSpace 𝓘(ℝ, E) x),
        HasDerivAt (fun s => hessTensorAt (g s) (u s) x V)
          ((hessTensorAt (g t) ut x -
              bilinearCovectorComp (leviCivitaVariation g t x)
                (differential1FormFun (I := 𝓘(ℝ, E)) (u t) x)) V) t

section Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Chart partial derivatives commute with the time derivative. -/
theorem partialDeriv_scalarOnE_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    {u : ℝ → M → ℝ} {ut : M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (J ×ˢ univ))
    (hut : ∀ y, HasDerivAt (fun s => u s y) (ut y) t) (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target) (v : E) :
    HasDerivAt (fun s => fderiv ℝ (scalarOnE (I := I) α (u s)) y v)
      (fderiv ℝ (scalarOnE (I := I) α ut) y v) t := by
  let Φ : ℝ × E → ℝ := fun p => scalarOnE (I := I) α (u p.1) p.2
  have hΦ : ContDiffAt ℝ ∞ Φ (t, y) :=
    (scalarOnE_contDiffOn_prod (I := I) α hu).contDiffAt
      (prod_mem_nhds (hJ.mem_nhds ht) ((isOpen_extChartAt_target (I := I) α).mem_nhds hy))
  have h := DifferentialGeometry.Analysis.fderiv_deriv_hasDerivAt_comm Φ t y v hΦ
  have hfun : (fun y' => deriv (fun s => Φ (s, y')) t) = scalarOnE (I := I) α ut :=
    funext fun y' => (hut ((extChartAt I α).symm y')).deriv
  rw [hfun] at h
  exact h

/-- Second chart partial derivatives commute with the time derivative. -/
theorem chartIteratedPartialDeriv_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    {u : ℝ → M → ℝ} {ut : M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (J ×ˢ univ))
    (hut : ∀ y, HasDerivAt (fun s => u s y) (ut y) t) (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target) (i j : Fin (Module.finrank ℝ E)) :
    HasDerivAt (fun s => chartIteratedPartialDeriv (I := I) α (u s) i j y)
      (chartIteratedPartialDeriv (I := I) α ut i j y) t := by
  let Φ : ℝ × E → ℝ := fun p => partialDeriv j (scalarOnE (I := I) α (u p.1)) p.2
  have hopen : IsOpen (interior (extChartAt I α).target) := isOpen_interior
  have hyi : y ∈ interior (extChartAt I α).target := by
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy
  have hΦ : ContDiffAt ℝ ∞ Φ (t, y) :=
    (RicciFlow.Geometry.Metric.Family.scalarPartial_joint_within hJ.uniqueDiffOn hu α j).contDiffAt
      (prod_mem_nhds (hJ.mem_nhds ht) (hopen.mem_nhds hyi))
  have h := DifferentialGeometry.Analysis.fderiv_deriv_hasDerivAt_comm Φ t y
    (chartModelBasis E i) hΦ
  have hfun : (fun y' => deriv (fun s => Φ (s, y')) t) =ᶠ[𝓝 y]
      partialDeriv j (scalarOnE (I := I) α ut) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) α).mem_nhds hy] with y' hy'
    exact (partialDeriv_scalarOnE_hasDerivAt hJ ht hu hut α hy' (chartModelBasis E j)).deriv
  rw [hfun.fderiv_eq] at h
  exact h

/-- The time derivative of the Hessian for a fixed metric. -/
theorem hessTensorAt_fixedMetric_hasDerivAt (G : SmoothRiemannianMetric I M) {J : Set ℝ}
    (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) {u : ℝ → M → ℝ} {ut : M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (J ×ˢ univ))
    (hut : ∀ y, HasDerivAt (fun s => u s y) (ut y) t) (x : M)
    (V : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun s => hessTensorAt G (u s) x V) (hessTensorAt G ut x V) t := by
  have hV : V = vec2 (V 0) (V 1) := by
    funext p
    fin_cases p <;> rfl
  rw [hV]
  simp only [hessTensorAt_apply]
  have hy0 : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have key : ∀ i j, HasDerivAt (fun s => chartHessianTensor G x (u s) i j x)
      (chartHessianTensor G x ut i j x) t := by
    intro i j
    simp only [chartHessianTensor_def]
    refine (chartIteratedPartialDeriv_hasDerivAt hJ ht hu hut x hy0 i j).sub
      (HasDerivAt.fun_sum fun k _ => ?_)
    exact (partialDeriv_scalarOnE_hasDerivAt hJ ht hu hut x hy0 (chartModelBasis E k)).const_mul _
  simp only [hessFun, LinearMap.mk₂_apply]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (key i j).const_mul _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Slices of a jointly smooth family are smooth. -/
theorem contMDiff_slice_of_joint {J : Set ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (J ×ˢ univ))
    {s : ℝ} (hs : s ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := by
  have h := hu.comp (s := univ) (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun y _ => ⟨hs, mem_univ y⟩)
  exact contMDiffOn_univ.mp h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The differential at a point commutes with the time derivative. -/
theorem mvfderiv_hasDerivAt_of_joint {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    {u : ℝ → M → ℝ} {ut : M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (J ×ˢ univ))
    (hutsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ ut)
    (hut : ∀ y, HasDerivAt (fun s => u s y) (ut y) t) (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun s => mvfderiv (I := I) (u s) x v) (mvfderiv (I := I) ut x v) t := by
  have hswap := fixedBaseOnRegularity_of_timeDerivWithin (I := I)
    (timeSet := J) (regularSet := {t}) (u := (univ : Set M)) (F := u) (Ft := fun _ => ut)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl; exact ht)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl; exact hJ.mem_nhds ht)
    (by
      intro s hs y _
      rcases mem_singleton_iff.mp hs with rfl
      exact (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun s hs y _ => (contMDiff_slice_of_joint hu hs).mdifferentiableAt (by simp))
    (fun _ _ y _ => hutsm.mdifferentiableAt (by simp))
    (by
      intro s hs y
      rcases mem_singleton_iff.mp hs with rfl
      exact (hut y).hasDerivWithinAt)
  exact (hswap t (mem_singleton t) x (mem_univ x) v).hasDerivAt (hJ.mem_nhds ht)

/-- **The Hessian time derivative under a metric variation**, on any boundaryless manifold. -/
theorem hessTensorAt_hasDerivAt_of_metric_variation [T2Space M]
    (g : ℝ → SmoothRiemannianMetric I M)
    (h : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (t : ℝ)
    (hderiv : ∀ x v w, HasDerivAt (fun s => (g s).inner x v w) (h x (vec2 v w)) t)
    (hsmooth : ∀ (Y Z : ContMDiffSection I E ∞ (TangentSpace I)) (x : M),
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (g p.1).inner p.2 (Y p.2) (Z p.2)) (t, x))
    {J : Set ℝ} (hJ : IsOpen J) (ht : t ∈ J) {u : ℝ → M → ℝ} {ut : M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) (J ×ˢ univ))
    (hutsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ ut)
    (hut : ∀ y, HasDerivAt (fun s => u s y) (ut y) t) (x : M) (V : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun s => hessTensorAt (g s) (u s) x V)
      ((hessTensorAt (g t) ut x -
          bilinearCovectorComp (leviCivitaVariation g t x)
            (differential1FormFun (I := I) (u t) x)) V) t := by
  let D : ℝ → (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    fun s => CovariantDerivative.difference (LeviCivita (g s)) (LeviCivita (g t)) x
  have hDd : HasDerivAt D (leviCivitaVariation g t x) t :=
    leviCivita_difference_hasDerivAt g h t hderiv hsmooth x
  have hsplit : ∀ s ∈ J, hessTensorAt (g s) (u s) x =
      hessTensorAt (g t) (u s) x - bilinearCovectorComp (D s) (differential1FormFun (u s) x) := by
    intro s hs
    have hc := hess_sub_conn (metricCov (g s)) (metricCov (g t)) (metricCov_smooth (g s))
      (metricCov_smooth (g t)) (u s) (contMDiff_slice_of_joint hu hs) x
    rw [hessianSec_eq_hessTensorAt (g s) (contMDiff_slice_of_joint hu hs) x,
      hessianSec_eq_hessTensorAt (g t) (contMDiff_slice_of_joint hu hs) x, duSec_apply,
      sub_eq_iff_eq_add] at hc
    rw [hc]
    change _ = _ - bilinearCovectorComp
      (CovariantDerivative.difference (metricCov (g s)) (metricCov (g t)) x) _
    abel
  have hW : HasDerivAt (fun s => D s (V 1) (V 0)) (leviCivitaVariation g t x (V 1) (V 0)) t := by
    have h2 := (hDd.clm_apply (hasDerivAt_const t (V 1))).clm_apply (hasDerivAt_const t (V 0))
    simpa using h2
  have hW0 : D t (V 1) (V 0) = 0 := by
    obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
      (n := (⊤ : ℕ∞)) x (V 1)
    have hself : D t (Y x) = (LeviCivita (g t)) Y x - (LeviCivita (g t)) Y x := by
      change (IsCovariantDerivativeOn.difference _ _ x) (Y x) = _
      rw [IsCovariantDerivativeOn.difference_apply _ _ (Set.mem_univ x) Y.mdifferentiableAt]
    rw [← hY, hself, sub_self]
    rfl
  have hB : HasDerivAt (fun s => mvfderiv (I := I) (u s) x (D s (V 1) (V 0)))
      (mvfderiv (I := I) (u t) x (leviCivitaVariation g t x (V 1) (V 0))) t := by
    let b := Module.finBasis ℝ (TangentSpace I x)
    have hexp : ∀ (f : M → ℝ) (Z : TangentSpace I x),
        mvfderiv (I := I) f x Z = ∑ k, b.repr Z k * mvfderiv (I := I) f x (b k) := by
      intro f Z
      conv_lhs => rw [← b.sum_repr Z]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    have hc : ∀ k, HasDerivAt (fun s => b.repr (D s (V 1) (V 0)) k)
        (b.repr (leviCivitaVariation g t x (V 1) (V 0)) k) t := by
      intro k
      let c := LinearMap.toContinuousLinearMap (b.coord k)
      exact c.hasFDerivAt.comp_hasDerivAt t hW
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (hc k).mul (mvfderiv_hasDerivAt_of_joint hJ ht hu hutsm hut x (b k))
    rw [show (fun s => mvfderiv (I := I) (u s) x (D s (V 1) (V 0))) =
        fun s => ∑ k, b.repr (D s (V 1) (V 0)) k * mvfderiv (I := I) (u s) x (b k) from
      funext fun s => hexp (u s) _]
    refine hsum.congr_deriv ?_
    rw [hW0, hexp (u t)]
    simp
  have hA := hessTensorAt_fixedMetric_hasDerivAt (g t) hJ ht hu hut x V
  have hBeq : ∀ (L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
      (f : M → ℝ), bilinearCovectorComp L (differential1FormFun (I := I) f x) V =
        mvfderiv (I := I) f x (L (V 1) (V 0)) := by
    intro L f
    have happ : bilinearCovectorComp L (differential1FormFun (I := I) f x) V =
        differential1FormFun (I := I) f x (fun _ : Fin 1 => L (V 1) (V 0)) :=
      bilinearCovectorComp_apply L (differential1FormFun (I := I) f x) V
    rw [happ, differential1FormFun_apply_eq_mvfderiv]
  refine ((hA.sub hB).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hJ.mem_nhds ht] with s hs
    rw [hsplit s hs, sub_apply, hBeq]
    rfl
  · rw [sub_apply, hBeq]

end Proof

universe u' uE' in
/-- **The Hessian time derivative under a metric variation**, proved. -/
theorem hessianMetricVariation : HessianMetricVariationStatement.{u', uE'} := by
  intro E _ _ _ M _ _ _ _ g h t hderiv hsmooth J hJ ht u ut hu hutsm hut x V
  exact hessTensorAt_hasDerivAt_of_metric_variation g h t hderiv hsmooth hJ ht hu hutsm hut x V

end RicciFlow.Geometry.HessianEvolution
