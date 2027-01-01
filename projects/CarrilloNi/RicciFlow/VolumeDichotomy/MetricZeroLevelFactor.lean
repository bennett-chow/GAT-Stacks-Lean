/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.MetricProductBusemann

/-! # The actual zero level identifies the specified metric product factor -/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy
variable {X Y N : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace N]

/-- An actual isometric realization of precisely the zero level is isometric
to the specified factor Y, with the canonical first-coordinate identification. -/
theorem exists_factor_isometry_of_zero_level
    (L : WithLp 2 (Y × ℝ) ≃ᵢ X) (i : N → X) (hi : Isometry i)
    (hrange : range i = {p : X | (L.symm p).ofLp.2 = 0}) :
    ∃ e : N ≃ᵢ Y, ∀ n, e n = (L.symm (i n)).ofLp.1 := by
  let f : N → Y := fun n => (L.symm (i n)).ofLp.1
  have hz (n : N) : (L.symm (i n)).ofLp.2 = 0 := by
    have h : i n ∈ range i := ⟨n,rfl⟩
    rw [hrange] at h
    exact h
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro n m
    have hp := withLp_prod_dist_sq (L.symm (i n)) (L.symm (i m))
    rw [hz n,hz m,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      L.symm.isometry.dist_eq,hi.dist_eq] at hp
    change dist (f n) (f m) = dist n m
    nlinarith [dist_nonneg (x := f n) (y := f m),dist_nonneg (x := n) (y := m)]
  have hsurj : Function.Surjective f := by
    intro y
    have h : L (WithLp.toLp 2 (y,0)) ∈ range i := by
      rw [hrange]
      change (L.symm (L (WithLp.toLp 2 (y,0)))).ofLp.2 = 0
      rw [L.symm_apply_apply]
    obtain ⟨n,hn⟩ := h
    refine ⟨n,?_⟩
    change (L.symm (i n)).ofLp.1 = y
    rw [hn,L.symm_apply_apply]
  let e : N ≃ᵢ Y := {
    toEquiv := Equiv.ofBijective f ⟨hf.injective,hsurj⟩
    isometry_toFun := hf }
  exact ⟨e,fun _ => rfl⟩
end RicciFlow.VolumeDichotomy
