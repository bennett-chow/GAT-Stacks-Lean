/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingJetCalculus

/-! # Reconstructing moving jets from a finite separating set of components -/

noncomputable section
open Filter Set
open scoped Topology ContDiff
open BryantBlueprint
namespace BryantLaw.MovingJetBound
variable {ι D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : Filter ι} {p : ι → D} {n : ℕ}

theorem const {v : ι → E} (h : ∃ K : ℝ, ∀ᶠ i in L, ‖v i‖ ≤ K) :
    MovingJetBound L p n (fun i _ => v i) := by
  apply of_orders
  intro j _
  cases j with
  | zero => simpa using h
  | succ j => exact ⟨0,.of_forall fun _ => by simp [iteratedFDeriv_succ_const]⟩

theorem sum {α : Type*} (s : Finset α) {u : α → ι → D → E}
    (hs : ∀ a ∈ s, ∀ᶠ i in L, ContDiffAt ℝ ∞ (u a i) (p i))
    (hu : ∀ a ∈ s, MovingJetBound L p n (u a)) :
    MovingJetBound L p n (fun i x => ∑ a ∈ s, u a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (p := p) (n := n) (L := L) (v := fun _ => (0 : E))
      ⟨0,.of_forall fun _ => by simp⟩)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hss (b) (hb : b ∈ s) := hs b (Finset.mem_insert_of_mem hb)
    apply (hu a (Finset.mem_insert_self ..)).add
      (ih hss fun b hb => hu b (Finset.mem_insert_of_mem hb))
    filter_upwards [hs a (Finset.mem_insert_self ..), (eventually_all_finset s).mpr hss]
      with i hi hsi
    exact ⟨hi,ContDiffAt.sum fun b hb => hsi b hb⟩

/-- Linear components determine bounded derivatives of a finite-dimensional field. -/
theorem of_components {α : Type*} [Finite α] {u : ι → D → E}
    (A : α → E →L[ℝ] ℝ) (hA : ∀ v : E, (∀ a, A a v = 0) → v = 0)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (u i) (p i))
    (hu : ∀ a, MovingJetBound L p n (fun i => A a ∘ u i)) : MovingJetBound L p n u := by
  classical
  let _ := Fintype.ofFinite α
  let B := ContinuousLinearMap.pi A
  have hinj : B.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => hA v (fun a => congrFun hv a)
  let K := B.toLinearMap.leftInverse.toContinuousLinearMap
  let Q (a : α) := K.comp (ContinuousLinearMap.single ℝ (fun _ : α => ℝ) a)
  have he (i : ι) (x : D) : (∑ a, Q a (A a (u i x))) = u i x := by
    change (∑ a, K (Pi.single a (A a (u i x)))) = _
    rw [← map_sum, show (∑ a, Pi.single a (A a (u i x))) = B (u i x) by ext; simp [B]]
    exact B.toLinearMap.leftInverse_apply_of_inj hinj _
  let z := fun a i => Q a ∘ (A a ∘ u i)
  have h := sum (p := p) (n := n) Finset.univ (u := z) (fun a _ => hs.mono fun i hi =>
    (Q a).contDiff.contDiffAt.comp _ ((A a).contDiff.contDiffAt.comp _ hi))
    (fun a _ => (hu a).clm (Q a) (hs.mono fun i hi => (A a).contDiff.contDiffAt.comp _ hi))
  exact h.congr (.of_forall fun i => .of_forall fun x => he i x)

theorem inverseGram {p : ι → Cart} {G : ι → Cart → CartesianBilinear}
    (h : MovingJetBound L p n G)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (G i) (p i) ∧ (G i (p i)).IsInvertible)
    (hp : MovingJetBound L p 0 (fun i x => (G i x).inverse)) :
    MovingJetBound L p n (fun i x => (G i x).inverse) := by
  let e : Cart ≃L[ℝ] CartesianCovector := (InnerProductSpace.toDual ℝ Cart).toContinuousLinearEquiv
  let d := e.symm.toContinuousLinearMap
  let A := (ContinuousLinearMap.compL ℝ Cart CartesianCovector Cart) d
  let B := (ContinuousLinearMap.compL ℝ CartesianCovector Cart Cart).flip d
  have hu : ∀ᶠ i in L, ContDiffAt ℝ ∞ (A ∘ G i) (p i) ∧ IsUnit (A (G i (p i))) := by
    filter_upwards [hs] with i hi
    refine ⟨A.contDiff.contDiffAt.comp _ hi.1, ?_⟩
    obtain ⟨q,hq⟩ := hi.2
    change IsUnit (d.comp (G i (p i)))
    rw [← hq]
    exact ((ContinuousLinearEquiv.unitsEquiv ℝ Cart).symm (q.trans e.symm)).isUnit
  obtain ⟨J,hJ⟩ := zero_iff.mp hp
  have hinv : MovingJetBound L p 0 (fun i x => Ring.inverse (A (G i x))) := by
    apply zero_iff.mpr
    refine ⟨J * ‖e.toContinuousLinearMap‖, ?_⟩
    filter_upwards [hJ] with i hi
    rw [ContinuousLinearMap.ringInverse_eq_inverse]
    change ‖(d.comp (G i (p i))).inverse‖ ≤ _
    have hd : d.IsInvertible := ⟨e.symm, rfl⟩
    rw [hd.inverse_comp_of_left]
    simpa [d] using ((G i (p i)).inverse.opNorm_comp_le e.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have hI := (h.clm A (hs.mono fun _ hi => hi.1)).ringInverse hu hinv
  have hIS : ∀ᶠ i in L, ContDiffAt ℝ ∞ (fun x => Ring.inverse (A (G i x))) (p i) := by
    filter_upwards [hs] with i hi
    obtain ⟨q,hq⟩ := hi.2
    have hq' : (A (G i (p i))).IsInvertible :=
      ⟨q.trans e.symm, congrArg (fun s : CartesianBilinear => d.comp s) hq⟩
    change ContDiffAt ℝ ∞ (Ring.inverse ∘ (A ∘ G i)) (p i)
    rw [ContinuousLinearMap.ringInverse_eq_inverse]
    exact (hq'.contDiffAt_map_inverse.comp (p i) (A.contDiff.contDiffAt.comp (p i) hi.1))
  exact (hI.clm B hIS).congr (.of_forall fun i => .of_forall fun x =>
    (ContinuousLinearMap.inverse_eq_ringInverse e (G i x)).symm)

end BryantLaw.MovingJetBound
