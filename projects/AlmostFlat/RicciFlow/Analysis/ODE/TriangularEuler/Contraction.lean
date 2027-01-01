/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.TriangularEuler.Operator
import Mathlib.Topology.MetricSpace.Contracting

/-! # Actual nonlinear Green fixed points on a complete closed ball

Continuity, a uniform forcing bound and a state Lipschitz bound are the natural
inputs. The self-map and its fixed point are constructed in the proof.
-/
noncomputable section
open Set
namespace TriangularEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A genuine uniform contraction produces an actual continuous integral solution.
The forcing is controlled only on the specified compact time interval and state
ball. The returned curve is tied to the canonical integral and is unique in that ball. -/
theorem exists_green_fixedPoint {d e M L : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hdM : d * M ≤ e) (hdL : d * L < 1)
    (Ψ : ℝ → E × E × E → E × E × E)
    (hΨ : ContinuousOn (fun p : ℝ × (E × E × E) => Ψ p.1 p.2)
      (Icc (-d) d ×ˢ Metric.closedBall 0 e))
    (hbound : ∀ s ∈ Icc (-d) d, ∀ v : E × E × E, ‖v‖ ≤ e → ‖Ψ s v‖ ≤ M)
    (hlip : ∀ s ∈ Icc (-d) d, ∀ v w : E × E × E, ‖v‖ ≤ e → ‖w‖ ≤ e →
      ‖Ψ s v - Ψ s w‖ ≤ L * ‖v - w‖) :
    ∃ V : C(Icc (-d) d, E × E × E), ‖V‖ ≤ e ∧
      (∀ s : Icc (-d) d, V s = green (fun t => Ψ t (IccExtend (neg_le_self hd) V t)) s) ∧
      (∀ W : C(Icc (-d) d, E × E × E), ‖W‖ ≤ e →
        (∀ s : Icc (-d) d, W s = green (fun t => Ψ t (IccExtend (neg_le_self hd) W t)) s) →
        W = V) := by
  let X := C(Icc (-d) d, E × E × E)
  let B := Metric.closedBall (0 : X) e
  have hnorm (v : B) : ‖(v : X)‖ ≤ e := by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using v.property
  let force (v : B) : X := ⟨fun s => Ψ s (v.val s), by
    apply hΨ.comp_continuous (continuous_subtype_val.prodMk v.val.continuous)
    intro s
    exact ⟨s.property, by simpa only [Metric.mem_closedBall, dist_zero_right] using
      (v.val.norm_coe_le_norm s).trans (hnorm v)⟩⟩
  have hforce (v : B) : ‖force v‖ ≤ M := by
    apply (ContinuousMap.norm_le _ hM).mpr
    intro s
    exact hbound s s.property (v.val s) ((v.val.norm_coe_le_norm s).trans (hnorm v))
  have hforce_sub (v w : B) : ‖force v - force w‖ ≤ L * ‖(v : X) - (w : X)‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).mpr
    intro s
    exact (hlip s s.property (v.val s) (w.val s)
      ((v.val.norm_coe_le_norm s).trans (hnorm v))
      ((w.val.norm_coe_le_norm s).trans (hnorm w))).trans
      (mul_le_mul_of_nonneg_left (((v : X) - (w : X)).norm_coe_le_norm s) hL)
  have hmap (v : B) : ‖greenCLM (E := E) hd (force v)‖ ≤ e := by
    calc
      _ ≤ ‖greenCLM (E := E) hd‖ * ‖force v‖ := (greenCLM (E := E) hd).le_opNorm _
      _ ≤ d * M := mul_le_mul (norm_greenCLM_le (E := E) hd) (hforce v) (norm_nonneg _) hd
      _ ≤ e := hdM
  let φ : B → B := fun v => ⟨greenCLM (E := E) hd (force v), by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using hmap v⟩
  have hc : ContractingWith ⟨d * L, mul_nonneg hd hL⟩ φ := by
    refine ⟨hdL, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    change dist (greenCLM (E := E) hd (force v)) (greenCLM (E := E) hd (force w)) ≤
      (d * L) * dist (v.val : C(Icc (-d) d, E × E × E)) w.val
    rw [dist_eq_norm, dist_eq_norm]
    calc
      _ ≤ d * ‖force v - force w‖ := norm_greenCLM_sub_le (E := E) hd _ _
      _ ≤ d * (L * ‖(v : X) - (w : X)‖) := mul_le_mul_of_nonneg_left (hforce_sub v w) hd
      _ = _ := by ring
  let : CompleteSpace B := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let : Nonempty B := ⟨⟨0, by simp [B, he]⟩⟩
  let v := hc.fixedPoint φ
  have hv : φ v = v := hc.fixedPoint_isFixedPt
  have heq (w : B) (s : Icc (-d) d) :
      greenCLM (E := E) hd (force w) s =
        green (fun t => Ψ t (IccExtend (neg_le_self hd) w.val t)) s := by
    rw [greenCLM_apply]
    apply green_congrOn_Icc (neg_nonpos.mpr hd) hd _ s.property
    intro t ht
    simp only [IccExtend_of_mem (neg_le_self hd) _ ht, force]
    rfl
  refine ⟨v.val, hnorm v, ?_, ?_⟩
  · intro s
    have h := congrArg (fun w : B => w.val s) hv
    exact h.symm.trans (heq v s)
  · intro W hW hWeq
    let w : B := ⟨W, by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hW⟩
    have hw : φ w = w := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro s
      exact (heq w s).trans (hWeq s).symm
    exact congrArg Subtype.val (hc.fixedPoint_unique hw)

end TriangularEuler
