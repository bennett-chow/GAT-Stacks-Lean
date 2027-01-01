/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DivisorCorrection
import RicciFlow.Analysis.Elliptic.TraceEllipticity
import RicciFlow.Analysis.Elliptic.TracePenalty

/-! # From the resolved equation in normal frames to the trace test -/

open Filter InnerProductSpace Laplacian
open scoped InnerProductSpace

namespace Real

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n d : ℕ}
  {w : X → H} {a D : Fin d → ℝ} {f : Fin d → X → ℝ} {ℓ u : X → ℝ}
  {δ L A B K c : ℝ} {y : X} {g : Fin n → ℝ}

/-- Pointwise input before estimating either curvature trace. The two real
axes measure the dual norm in normal frames. The equation contributes
the term -L, the smooth remainder r and the signed logarithms. -/
def HasResolutionFrame (w : X → H) (a D : Fin d → ℝ) (f : Fin d → X → ℝ)
    (ℓ u : X → ℝ) (δ L A B c : ℝ) (y : X) (g : Fin n → ℝ) : Prop :=
  ∃ (s r : Fin n → ℝ) (disk : Fin n → ℂ → X) (dual : Fin n → ℂ → H)
    (p q b : Fin n → Fin n → ℝ),
    (∑ i, s i ^ 2 = ‖w y‖ ^ 2) ∧ (∀ i, g i * s i ^ 2 = 1) ∧
    (∀ k, disk k 0 = y) ∧ (∀ k, dual k 0 = w y) ∧
    (∀ k, AnalyticAt ℂ (fun z => ⟪w (disk k z), dual k z⟫_ℂ) 0) ∧
    (∀ k, ContDiffAt ℝ 2 (fun z => ‖dual k z‖ ^ 2) 0) ∧
    (∀ k, HasTensorAxis (fun t : ℝ => ‖dual k (t • (1 : ℂ))‖ ^ 2) s (p k)) ∧
    (∀ k, HasTensorAxis (fun t : ℝ => ‖dual k (t • Complex.I)‖ ^ 2) s (q k)) ∧
    (∀ i, ∑ k, -(p k i + q k i) =
      4 * (-L + r i - ∑ l, a l * (Δ (f l ∘ disk i) 0 / 4) - ∑ k, b i k)) ∧
    (∀ i, -(A * s i ^ 2) ≤ r i) ∧ (∀ i k, b i k ≤ B * s k ^ 2) ∧
    (∀ i l, IsSectionLog (f l ∘ disk i) δ (D l) (s i ^ 2)) ∧
    (∀ k, ContDiffAt ℝ 2 (ℓ ∘ disk k) 0) ∧ (∀ k, ContDiffAt ℝ 2 (u ∘ disk k) 0) ∧
    ∀ k, 4 * (c * s k ^ 2 - 1) ≤ Δ (ℓ ∘ disk k) 0 - Δ (u ∘ disk k) 0

/-- The correction, its trace and the Ricci bound all use the same sections. -/
theorem HasResolutionFrame.trace (frame : HasResolutionFrame w a D f ℓ u δ L A B c y g)
    (hd : 0 < δ) (hA : 0 ≤ A) (cost : ∀ i, 0 ≤ D i) (hK : 0 < K) :
    ∃ F : HasTraceFrame (Fin n) w (fun z => divisorCorrection a f z + K * (ℓ z - u z))
      L (A + ∑ i, |a i| * D i) B K c n y, ∀ i, g i * F.weight i ^ 2 = 1 := by
  obtain ⟨s, r, disk, dual, p, q, b, total, inv, center, value, pairing, smooth, hor, ver,
    curv, low, high, sections, hl, hu, forms⟩ := frame
  have ric := fun i => corrected_ricci (L := L) a hd hA (sq_nonneg _) cost (sections i) (low i)
  have hp := fun k => (divisorCorrection_disk a fun i => (sections k i).1).1
  refine ⟨⟨s, fun i => -L + r i - ∑ l, a l * (Δ (f l ∘ disk i) 0 / 4),
    fun i => ∑ k, b i k, fun k => Δ (divisorCorrection a f ∘ disk k) 0 / 4,
    disk, dual, p, q, total, fun i => (ric i).1, fun i => (ric i).2, target_trace_le total high,
    center, value, pairing, smooth, fun k => (hp k).add (((hl k).sub (hu k)).const_smul K),
    hor, ver, curv, ?_⟩, inv⟩
  have test := penalty_trace (p := fun k => Δ (divisorCorrection a f ∘ disk k) 0 / 4)
    hK.le total hp hl hu (fun k => by ring) forms
  rw [Fintype.card_fin] at test
  exact test

end Real
