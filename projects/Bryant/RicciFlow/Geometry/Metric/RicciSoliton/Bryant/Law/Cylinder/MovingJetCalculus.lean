/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.JetComposition
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.AngularJets

/-! # Differentiation, composition and the radial derivative in a moving family -/

noncomputable section
open Filter Set
open scoped Topology ContDiff
open BryantBlueprint
namespace BryantLaw.MovingJetBound
variable {ι D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : Filter ι} {p : ι → D} {n : ℕ}

theorem order {u : ι → D → E} (h : MovingJetBound L p n u) {j : ℕ} (hj : j ≤ n) :
    ∃ K : ℝ, ∀ᶠ i in L, ‖iteratedFDeriv ℝ j (u i) (p i)‖ ≤ K := by
  obtain ⟨K,_,h⟩ := h
  exact ⟨K,h.mono fun _ hi => hi j hj⟩

theorem fixed {u : D → E} {x : D} (hs : ContDiffAt ℝ ∞ u x) (hp : Tendsto p L (𝓝 x)) :
    MovingJetBound L p n (fun _ => u) := by
  apply of_orders
  intro j _
  have ht := ((hs.continuousAt_iteratedFDeriv (by simp : (j : ℕ∞ω) ≤ ∞)).norm.tendsto).comp hp
  exact ⟨_,(ht.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hi => hi.le⟩

theorem fderiv {u : ι → D → E} (h : MovingJetBound L p (n + 1) u) :
    MovingJetBound L p n (fun i => _root_.fderiv ℝ (u i)) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,h.mono fun i hi j hj => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hi (j + 1) (by omega)

theorem succ_of_fderiv {u : ι → D → E} (hu : MovingJetBound L p 0 u)
    (hd : MovingJetBound L p n (fun i => _root_.fderiv ℝ (u i))) :
    MovingJetBound L p (n + 1) u := by
  apply of_orders
  intro j hj
  cases j with
  | zero => exact hu.order le_rfl
  | succ j =>
    obtain ⟨K,hK⟩ := hd.order (show j ≤ n by omega)
    exact ⟨K,by simpa only [norm_iteratedFDeriv_fderiv] using hK⟩

theorem comp {u : ι → D → E} {v : ι → E → F} (hu : MovingJetBound L p n u)
    (hv : MovingJetBound L (fun i => u i (p i)) n v)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (u i) (p i) ∧ ContDiffAt ℝ ∞ (v i) (u i (p i))) :
    MovingJetBound L p n (fun i => v i ∘ u i) := by
  obtain ⟨A,hA,hu⟩ := hu
  obtain ⟨B,_,hv⟩ := hv
  apply of_orders
  intro j hj
  refine ⟨(j.factorial : ℝ)*B*A^j,?_⟩
  filter_upwards [hu,hv,hs] with i hui hvi hsi
  exact JetBoundAlong.norm_comp_at hsi.1 hsi.2 (fun k hk => hvi k (hk.trans hj))
    (fun k hk hk' => (hui k (hk'.trans hj)).trans (le_self_pow₀ hA (by omega)))

theorem ringInverse [CompleteSpace E] {A : ι → D → E →L[ℝ] E} (h : MovingJetBound L p n A)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (A i) (p i) ∧ IsUnit (A i (p i)))
    (hi : MovingJetBound L p 0 (fun i x => Ring.inverse (A i x))) :
    MovingJetBound L p n (fun i x => Ring.inverse (A i x)) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hi⟩ := zero_iff.mp hi
  apply of_orders
  intro j hj
  refine ⟨(j.factorial : ℝ) * ((j.factorial : ℝ) * max B 1 ^ (j + 1)) * C ^ j, ?_⟩
  filter_upwards [hs,h,hi] with i hsi hi' hi''
  exact DifferentialGeometry.Analysis.norm_iteratedFDeriv_inverse_comp_le (A i) (p i) j B C
    (hsi.1.of_le (by simp)) (hsi.1.continuousAt (Units.isOpen.mem_nhds hsi.2)) hi''
    (fun k hk hk' => (hi' k (hk'.trans hj)).trans (le_self_pow₀ hC (by omega)))

/-- Every mixed derivative with a radial slot is a derivative of the radial
partial. The pure angular derivatives are taken on the fixed-height slice. -/
theorem of_angular_radial {p : ι → ℝ × D} {H : ι → ℝ × D → F}
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (H i) (p i))
    (ha : MovingJetBound L (fun i => (p i).2) (n + 1) (fun i y => H i ((p i).1, y)))
    (ht : MovingJetBound L p n (fun i => timePartial (H i))) :
    MovingJetBound L p (n + 1) H := by
  apply of_orders
  intro j hj
  obtain ⟨A,hA⟩ := ha.order hj
  cases j with
  | zero => exact ⟨A,by simpa using hA⟩
  | succ j =>
    obtain ⟨B,hB⟩ := ht.order (show j ≤ n by omega)
    refine ⟨(2:ℝ)^(j + 1) * max A B, ?_⟩
    filter_upwards [hs,hA,hB] with i hsi hai hbi
    apply (norm_jet_le_angular_radial hsi j).trans
    rw [angularJet_eq_slice hsi]
    exact mul_le_mul_of_nonneg_left (max_le_max hai hbi) (by positivity)

end BryantLaw.MovingJetBound
