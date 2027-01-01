/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Intrinsic
import DifferentialGeometry.Bundle.PartialMfderiv.Interior
import DifferentialGeometry.Geometry.Metric.Family.CovariantDerivativeBounds

/-!
# The time derivative of the Levi-Civita derivative of a tensor family along a Ricci flow

* `flow_covStep_hasDerivAt_on`: for a family `A(s)` of covariant `r`-tensor fields, jointly
  smooth on an open time set `J ∋ t`, with slot-wise time derivative `Ȧ` at `t`, the time
  derivative of `∇_{g(s)} A(s)` at fixed vectors is `∇_{g(t)} Ȧ - Σᵢ A(t)(…, Γ̇(vᵢ, w), …)`.
  This is the pinned package's Thurston-chapter `GC.Geometry.flow_covStep_hasDerivAt` with the
  regular times of the flow replaced by `J`; the proof is the same.
* `family_apply_sections_contMDiffOn'`: jointly smooth coordinate components give jointly smooth
  values on smooth vector fields (the package's `GC.Geometry.family_apply_sections_contMDiffOn`).
* `exists_tensor0S_of_hasDerivAt`: slot-wise time derivatives of a family of tensors at a point
  form a tensor.
-/

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates
open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.ThirdCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

omit [I.Boundaryless] [T2Space M] in
theorem section_apply_contMDiff {r : ℕ} (A : TF r)
    (V : Fin r → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => A y (fun i => V i y)) := fun y =>
  TensorMultilinear.contMDiffAt_section_apply (fun b => A b) (A.contMDiff y)
    (fun i b => V i b) (fun i => (V i).contMDiff y)

omit [I.Boundaryless] [T2Space M] in
theorem hasDerivAt_apply_update {r : ℕ} {x : M}
    {B : ℝ → Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r x}
    {Bd : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r x}
    {t : ℝ} (hB : ∀ u, HasDerivAt (fun s => B s u) (Bd u) t)
    (u : Fin r → TangentSpace I x) (q : Fin r) {Y : ℝ → TangentSpace I x}
    {Yd : TangentSpace I x} (hY : HasDerivAt Y Yd t) :
    HasDerivAt (fun s => B s (Function.update u q (Y s)))
      (Bd (Function.update u q (Y t)) + B t (Function.update u q Yd)) t := by
  classical
  let e := Module.finBasis ℝ (TangentSpace I x)
  have hexp : ∀ (L : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) r x)
      (y : TangentSpace I x), L (Function.update u q y) =
        ∑ k, e.repr y k * L (Function.update u q (e k)) := by
    intro L y
    have h := congrArg (L.toContinuousLinearMap u q) (e.sum_repr y).symm
    simp only [map_sum, map_smul, smul_eq_mul] at h
    exact h
  have hc : ∀ k, HasDerivAt (fun s => e.repr (Y s) k) (e.repr Yd k) t := fun k =>
    ((e.coord k).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hY)
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (fun k _ => (hc k).mul (hB (Function.update u q (e k))))
  have hfun : (fun s => B s (Function.update u q (Y s))) =
      fun s => ∑ k ∈ Finset.univ, e.repr (Y s) k * B s (Function.update u q (e k)) :=
    funext fun s => hexp (B s) (Y s)
  rw [hfun]
  convert hsum using 1
  · funext s; simp
  · rw [hexp Bd, hexp (B t), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **The time derivative of `∇A` along a Ricci flow**, for a family jointly smooth on an open
time set `J ∋ t`. -/
theorem flow_covStep_hasDerivAt_on {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {r : ℕ} (A : ℝ → TF r) (Ad : TF r) {J : Set ℝ} (hJ : IsOpen J)
    (hA : ∀ V : Fin r → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => A p.1 p.2 (fun i => V i p.2))
        (J ×ˢ univ))
    {t : ℝ} (htJ : t ∈ J) (ht : t ∈ D.regular)
    (hAd : ∀ y (v : Fin r → TangentSpace I y), HasDerivAt (fun s => A s y v) (Ad y v) t)
    (x : M) (w : TangentSpace I x) (v : Fin r → TangentSpace I x) :
    HasDerivAt (fun s => covStep (S.family.metric s) r (A s) x (Fin.cons w v))
      (covStep (S.family.metric t) r Ad x (Fin.cons w v) -
        ∑ i, A t x (Function.update v i (leviCivitaVariation S.family.metric t x (v i) w))) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E) (V := TangentSpace I)
    (n := (⊤ : ℕ∞)) x w
  choose V hV using fun a : Fin r => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (v a)
  have hv : v = fun q => V q x := funext fun q => (hV q).symm
  subst hv hX
  have hfun : (fun s => covStep (S.family.metric s) r (A s) x (Fin.cons (X x) fun q => V q x)) =
      fun s => mvfderiv I (fun y => A s y (fun q => V q y)) x (X x) -
        ∑ q : Fin r, A s x (Function.update (fun b => V b x) q
          ((leviCivitaConnectionOfMetric (S.family.metric s)) (fun y => V q y) x (X x))) :=
    funext fun s => covStep_eval_smooth_slots _ r (A s) X V x
  rw [hfun, covStep_eval_smooth_slots _ r Ad X V x]
  have hint : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
      (fun p : ℝ × M => A p.1 p.2 (fun i => V i p.2)) (t, x) :=
    ((hA V).contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨htJ, mem_univ x⟩)).of_le
      (by
        change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top)
  have h1 := hasDerivAt_mvfderiv_of_contMDiffAt (F := fun s y => A s y (fun q => V q y))
    (Ft := fun y => Ad y (fun q => V q y)) hint hF
    (fun s => (section_apply_contMDiff (A s) V x).mdifferentiableAt (by simp))
    ((section_apply_contMDiff Ad V x).mdifferentiableAt (by simp))
    (fun y => hAd y _) (X x)
  have h2 : ∀ q ∈ (Finset.univ : Finset (Fin r)), HasDerivAt
      (fun s => A s x (Function.update (fun b => V b x) q
        ((leviCivitaConnectionOfMetric (S.family.metric s)) (fun y => V q y) x (X x))))
      (Ad x (Function.update (fun b => V b x) q
          ((leviCivitaConnectionOfMetric (S.family.metric t)) (fun y => V q y) x (X x))) +
        A t x (Function.update (fun b => V b x) q
          (leviCivitaVariation S.family.metric t x (V q x) (X x)))) t := fun q _ =>
    hasDerivAt_apply_update (hAd x) _ q
      (leviCivita_hasDerivAt_of_solution S hS ⟨t, ht⟩
        ((V q).contMDiff x |>.mdifferentiableAt (by simp)) (X x))
  have h3 := h1.sub (HasDerivAt.sum h2)
  convert h3 using 1
  · funext s; simp
  · rw [Finset.sum_add_distrib]
    ring

omit [T2Space M] in
/-- Jointly smooth coordinate components give jointly smooth values on smooth vector fields. -/
theorem family_apply_sections_contMDiffOn' {J : Set ℝ} {s : ℕ} (B : ℝ → TF s)
    (hB : ∀ (x₀ : M) (n : Fin s → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => B p.1 p.2 (frameTuple (coordinateFrameAt (I := I) x₀) p.2 n))
        (J ×ˢ chartLeviCivitaGoodSet (I := I) x₀))
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => B p.1 p.2 (fun i => V i p.2)) (J ×ˢ (univ : Set M)) := by
  classical
  intro p hp
  let u := chartLeviCivitaGoodSet (I := I) p.2
  let e := trivializationAt E (TangentSpace I : M → Type _) p.2
  let b := Module.finBasis ℝ E
  let c : Fin s → CoordinateIdx (𝕜 := ℝ) E → M → ℝ := fun i j y =>
    e.localFrameCoeff I b j y (V i y)
  have hsub : u ⊆ e.baseSet := fun _ hy => chartLeviCivitaGoodSet_mem_baseSet hy
  have hc : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (c i j) u := fun i j =>
    contMDiffOn_localFrameCoeff (I := I) (e := e) b (chartLeviCivitaGoodSet_isOpen (I := I) p.2)
      hsub ((V i).contMDiff.contMDiffOn) j
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => ∑ n : Fin s → CoordinateIdx (𝕜 := ℝ) E,
        (∏ i, c i (n i) q.2) * B q.1 q.2 (frameTuple (coordinateFrameAt (I := I) p.2) q.2 n))
      (J ×ˢ u) := by
    intro q hq
    refine ContMDiffWithinAt.sum fun n _ => ?_
    refine (ContMDiffWithinAt.prod fun i _ => ?_).mul (hB p.2 n q hq)
    exact (hc i (n i) q.2 hq.2).comp q contMDiffWithinAt_snd (fun r hr => hr.2)
  have hn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => B q.1 q.2 (fun i => V i q.2)) (J ×ˢ u) := by
    apply hs.congr
    intro q hq
    have hy : q.2 ∈ e.baseSet := hsub hq.2
    have hexp : (fun i => V i q.2) =
        fun i => ∑ j, c i j q.2 • coordinateFrameAt (I := I) p.2 j q.2 :=
      funext fun i => Bundle.Trivialization.eq_sum_localFrameCoeff_smul (I := I) (e := e)
        (b := b) (s := fun y => V i y) hy
    rw [hexp]
    have key := ContinuousMultilinearMap.map_sum
      (B q.1 q.2 : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I q.2) ℝ)
      (fun i j => c i j q.2 • coordinateFrameAt (I := I) p.2 j q.2)
    refine key.trans (Finset.sum_congr rfl fun n _ => ?_)
    have key2 := ContinuousMultilinearMap.map_smul_univ
      (B q.1 q.2 : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I q.2) ℝ)
      (fun i => c i (n i) q.2) (fun i => coordinateFrameAt (I := I) p.2 (n i) q.2)
    exact key2.trans (smul_eq_mul _ _)
  have hx : p.2 ∈ u := self_mem_chartLeviCivitaGoodSet (I := I) p.2
  apply (hn p ⟨hp.1, hx⟩).mono_of_mem_nhdsWithin
  have hu : {q : ℝ × M | q.2 ∈ u} ∈ 𝓝 p :=
    ((chartLeviCivitaGoodSet_isOpen (I := I) p.2).preimage continuous_snd).mem_nhds hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu] with q hq hqu
  exact ⟨hq.1, hqu⟩

omit [I.Boundaryless] [T2Space M] in
/-- **Slot-wise time derivatives of a family of tensors form a tensor.** -/
theorem exists_tensor0S_of_hasDerivAt {s : ℕ} {x : M}
    (F : ℝ → Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s x)
    (Dv : (Fin s → TangentSpace I x) → ℝ) {t : ℝ}
    (hD : ∀ v, HasDerivAt (fun r => F r v) (Dv v) t) :
    ∃ L : Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) s x, ∀ v, L v = Dv v := by
  classical
  let m : MultilinearMap ℝ (fun _ : Fin s => TangentSpace I x) ℝ :=
    { toFun := Dv
      map_update_add' := by
        intro inst v i a b
        obtain rfl : inst = instDecidableEqFin s := Subsingleton.elim _ _
        refine (hD (Function.update v i (a + b))).unique ?_
        have h := (hD (Function.update v i a)).add (hD (Function.update v i b))
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
        simp only [Pi.add_apply]
        exact (F r : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I x)
          ℝ).map_update_add v i a b
      map_update_smul' := by
        intro inst v i c a
        obtain rfl : inst = instDecidableEqFin s := Subsingleton.elim _ _
        refine (hD (Function.update v i (c • a))).unique ?_
        have h := (hD (Function.update v i a)).const_mul c
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
        have h2 := (F r : ContinuousMultilinearMap ℝ (fun _ : Fin s => TangentSpace I x)
          ℝ).map_update_smul v i c a
        rw [smul_eq_mul] at h2
        dsimp only
        exact h2 }
  let e := Module.finBasis ℝ (TangentSpace I x)
  have hrepr : ∀ v : Fin s → TangentSpace I x, m v =
      ∑ idx : Fin s → Fin (Module.finrank ℝ (TangentSpace I x)),
        (∏ i, e.repr (v i) (idx i)) * m (fun i => e (idx i)) := by
    intro v
    conv_lhs => rw [show v = fun i => ∑ j, e.repr (v i) j • e j from
      funext fun i => (e.sum_repr (v i)).symm]
    rw [m.map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [m.map_smul_univ, smul_eq_mul]
  have hcont : Continuous m := by
    have hc : Continuous fun v : Fin s → TangentSpace I x =>
        ∑ idx : Fin s → Fin (Module.finrank ℝ (TangentSpace I x)),
          (∏ i, e.repr (v i) (idx i)) * m (fun i => e (idx i)) := by
      refine continuous_finsetSum _ fun idx _ => ?_
      refine Continuous.mul (continuous_finsetProd _ fun i _ => ?_) continuous_const
      exact ((e.coord (idx i)).continuous_of_finiteDimensional).comp (continuous_apply i)
    exact (funext hrepr : (m : (Fin s → TangentSpace I x) → ℝ) = _) ▸ hc
  exact ⟨⟨m, hcont⟩, fun v => rfl⟩

end RicciFlow.Geometry.ThirdCommutator
