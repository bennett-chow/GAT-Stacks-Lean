import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldTangents.VolumeWindows
import RicciFlow.CheegerNaber2015.VolumeScales.Counting

/-! Arbitrarily long pinched dyadic intervals with a fixed outer scale. -/
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold
open VolumeScales

/-- Stabilize the original volume profiles before selecting a common outer radius.
Every finite inward interval from it then has small total variation on an eventual
tail of the same original subsequence. -/
theorem exists_subsequence_of_long_pinched_dyadic_windows (P : ℕ → ℝ → ℝ)
    (hm : ∀ i, MonotoneOn (P i) (Ioi 0)) {B : ℝ}
    (hb : ∀ i r, 0 < r → r ≤ 1 → P i r ∈ Icc 0 B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ (η : ℝ), 0 < η → ∀ A : ℕ, ∃ α ≥ A,
      ∀ N : ℕ, ∀ᶠ k in atTop, P (σ k) (4*dyadicRadius α) -
        P (σ k) (dyadicRadius (α+N)/4) < η := by
  let r := dyadicRadius
  obtain ⟨F,hF,σ,hσ,H⟩ := (isCompact_pi_infinite (fun _ : ℕ =>
    (isCompact_Icc : IsCompact (Icc (0:ℝ) B)))).tendsto_subseq
    (fun k i => hb k (r i) (dyadicRadius_pos i) (dyadicRadius_antitone (Nat.zero_le i)))
  have hconv i : Tendsto (fun k => P (σ k) (r i)) atTop (𝓝 (F i)) :=
    (tendsto_pi_nhds.mp H) i
  have hanti : Antitone F := fun i j hij => le_of_tendsto_of_tendsto' (hconv j) (hconv i)
    (fun k => hm (σ k) (dyadicRadius_pos j) (dyadicRadius_pos i) (dyadicRadius_antitone hij))
  have hlower : BddBelow (range F) := ⟨0,fun _ ⟨i,hi⟩ => hi ▸ (hF i).1⟩
  have hlim := tendsto_atTop_ciInf hanti hlower
  refine ⟨σ,hσ,?_⟩
  intro η hη A
  obtain ⟨J,hA,hJ⟩ := ((eventually_ge_atTop A).and
    (hlim.eventually_lt_const (lt_add_of_pos_right _ hη))).exists
  refine ⟨J+2,by omega,?_⟩
  intro N
  have hless : F J - F (J+2+N+2) < η := by linarith [ciInf_le hlower (J+2+N+2)]
  have hu : 4*dyadicRadius (J+2) = r J := by dsimp [r,dyadicRadius]; rw [pow_add]; ring
  have hl : dyadicRadius (J+2+N)/4 = r (J+2+N+2) := by
    dsimp [r,dyadicRadius]; rw [pow_add (1/2:ℝ) (J+2+N) 2]; ring
  rw [hu,hl]
  exact ((hconv J).sub (hconv _)).eventually_lt_const hless

end DifferentialGeometry.FourManifold
