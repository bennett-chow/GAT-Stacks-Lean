/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularStopping
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.Analysis.Sobolev.EnergyScaling
import HarmonicMaps.Topology.MetricSpace.WitnessRadiusEnvelope

/-!
# A new bounded-interior stopping construction

This construction preserves the existing all-source Good predicate and
its public contracts. The new predicate has an explicit closed upper symmetry
radius. Its energy lower bound, candidate-center set, true source and baseline
remain the actual ones. Restricting the symmetry window changes the envelope
and, later, the chosen family; it is not an equivalence of constructions.

Source: Chow--Jiang--Naber, Chapter9, working v66,
`l:annular_decomp:interior_window_family` and the following bounded-failure argument.
No terminal covering or packing conclusion follows.
-/

open Set Metric MeasureTheory
open scoped NNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Actual persistent symmetry and nonsymmetry between half the candidate
radius and the specified CLOSED upper radius, together with the original
regularized-energy lower bound. -/
def windowedAnnularGoodRadius
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (D : Set E) (S : ℝ) (k : ℕ) (δ ε M : ℝ) (z : E) (q : ℝ) : Prop :=
  z ∈ D ∧
    (∀ σ : ℝ, q / 2 ≤ σ → σ ≤ S → ball z σ ⊆ Ω →
      IsQuantitativelySymmetric hu k δ z σ ∧
        ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ) ∧
    M - δ ≤ regularizedDirichletEnergy hu z q

/-- An old all-source certificate gives a bounded certificate, but the converse
and equality of the resulting envelopes are not asserted. -/
theorem annularGoodRadius.windowed
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    {D : Set E} {k : ℕ} {δ ε M q : ℝ} {z : E}
    (hgood : annularGoodRadius hu D k δ ε M z q) (S : ℝ) :
    windowedAnnularGoodRadius hu D S k δ ε M z q := by
  refine ⟨hgood.1, ?_, hgood.2.2⟩
  intro σ hσ _hupper hball
  exact hgood.2.1 σ hσ hball

/-- Increasing the candidate radius preserves a fixed upper symmetry window
and the actual energy condition by stationary monotonicity. -/
theorem IsDomainStationary.monotoneOn_windowedAnnularGoodRadius
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {R : ℝ} (hD : ∀ z ∈ D, ball z R ⊆ Ω)
    (S : ℝ) (k : ℕ) (δ ε M : ℝ) (z : E) :
    MonotoneOn (windowedAnnularGoodRadius hu D S k δ ε M z) (Ioc 0 R) := by
  intro q hq r hr hqr hg
  refine ⟨hg.1, ?_, ?_⟩
  · intro σ hσ hσS hball
    exact hg.2.1 σ (by linarith only [hqr, hσ]) hσS hball
  · exact hg.2.2.trans
      (h.monotoneOn_regularizedDirichletEnergy hΩ hΩb z (hD z hg.1) hq hr hqr)

/-- Both candidate radius and upper symmetry radius scale. The actual source
is pulled back and the regularized-energy baseline is unchanged. -/
theorem windowedAnnularGoodRadius_compAddSmul_iff
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (D : Set E) (S : ℝ) (k : ℕ) (δ ε M : ℝ) (b z : E) {r q : ℝ}
    (hr : 0 < r) (hq : 0 < q) :
    windowedAnnularGoodRadius (fun j => (hu j).compAddSmul b hr.ne')
        ((fun y : E => b + r • y) ⁻¹' D) S k δ ε M z q ↔
      windowedAnnularGoodRadius hu D (r * S) k δ ε M (b + r • z) (r * q) := by
  have hsurj : Function.Surjective (fun y : E => b + r • y) := by
    intro y
    refine ⟨r⁻¹ • (y - b), ?_⟩
    simp [smul_smul, hr.ne']
  have hball (σ : ℝ) :
      ball z σ ⊆ (fun y : E => b + r • y) ⁻¹' Ω ↔
        ball (b + r • z) (r * σ) ⊆ Ω := by
    rw [← Metric.preimage_add_smul_ball b z hr σ]
    exact hsurj.preimage_subset_preimage_iff
  have henergy := regularizedDirichletEnergy_compAddSmul hu b z hr hq
  constructor
  · rintro ⟨hz, hwindow, he⟩
    refine ⟨hz, ?_, by rwa [henergy] at he⟩
    intro σ hσ hσS hσΩ
    have hcancel : r * (σ / r) = σ := by field_simp [hr.ne']
    have hqσ : q / 2 ≤ σ / r := by
      apply (le_div_iff₀ hr).mpr
      nlinarith only [hσ]
    have hupper : σ / r ≤ S := (div_le_iff₀ hr).mpr (by nlinarith only [hσS])
    have hσball : ball z (σ / r) ⊆ (fun y : E => b + r • y) ⁻¹' Ω :=
      (hball (σ / r)).mpr (by simpa only [hcancel] using hσΩ)
    have hh := hwindow (σ / r) hqσ hupper hσball
    have hk := isQuantitativelySymmetric_compAddSmul_iff hu k δ b z hr (σ / r)
    have hk1 := isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε b z hr (σ / r)
    rw [hcancel] at hk hk1
    exact ⟨hk.mp hh.1, fun hs => hh.2 (hk1.mpr hs)⟩
  · rintro ⟨hz, hwindow, he⟩
    refine ⟨hz, ?_, by rwa [henergy]⟩
    intro σ hσ hσS hσΩ
    have hqσ : r * q / 2 ≤ r * σ := by
      have hh := mul_le_mul_of_nonneg_left hσ hr.le
      nlinarith only [hh]
    have hupper : r * σ ≤ r * S := mul_le_mul_of_nonneg_left hσS hr.le
    have hh := hwindow (r * σ) hqσ hupper ((hball σ).mp hσΩ)
    have hk := isQuantitativelySymmetric_compAddSmul_iff hu k δ b z hr σ
    have hk1 := isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε b z hr σ
    exact ⟨hk.mpr hh.1, fun hs => hh.2 (hk1.mp hs)⟩

/-- A strict query below the cap has a genuine certificate for the new bounded
window. This consumes the actual envelope and derives radial monotonicity from
stationarity; it does not assume an attaining witness. The generic envelope's
2-Lipschitz theorem applies unchanged to this same function. -/
theorem IsDomainStationary.exists_windowed_annular_witness_of_envelope_lt
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {D : Set E} {R S : ℝ} (hD : ∀ z ∈ D, ball z R ⊆ Ω)
    (k : ℕ) (δ ε M : ℝ) (P₀ : Set E) {x : E} {r : ℝ}
    (hcr : witnessRadiusEnvelope (1 / 2) R
      (windowedAnnularGoodRadius hu D S k δ ε M) P₀ x < r) (hrR : r ≤ R) :
    ∃ z, dist z x < r / 2 ∧ windowedAnnularGoodRadius hu D S k δ ε M z r := by
  obtain ⟨z, hz, hg⟩ := exists_witness_of_witnessRadiusEnvelope_lt
    (1 / 2) (by norm_num) R (windowedAnnularGoodRadius hu D S k δ ε M)
    (h.monotoneOn_windowedAnnularGoodRadius hΩ hΩb hD S k δ ε M) P₀ hcr hrR
  refine ⟨z, ?_, hg⟩
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    div_mul_eq_mul_div, one_mul] using hz

end DeGiorgi
end

open Set Metric MeasureTheory
open scoped NNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- A high-band point on the actual closed reduced tube yields a source-admissible
failed symmetry query within the declared upper window. -/
theorem exists_windowed_annular_failure_of_tube_high_band
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (D : Set E) (S : ℝ) (k : ℕ) (g ε M : ℝ) (P₀ : Set E)
    {R ρ b : ℝ} {x y : E}
    (hρ : 0 < ρ) (hρR : ρ / 50 ≤ R)
    (hρc : ρ ≤ witnessRadiusEnvelope (1 / 2) R
      (windowedAnnularGoodRadius hu D S k g ε M) P₀ x)
    (hy : y ∈ closedBall x (ρ / 100)) (hyD : y ∈ D)
    (hbg : b ≤ g)
    (hband : M - b ≤ regularizedDirichletEnergy hu y (ρ / 50)) :
    ∃ σ : ℝ, ρ / 100 ≤ σ ∧ σ ≤ S ∧ ball y σ ⊆ Ω ∧
      (¬ IsQuantitativelySymmetric hu k g y σ ∨
        IsQuantitativelySymmetric hu (k + 1) ε y σ) := by
  classical
  let c := witnessRadiusEnvelope (1 / 2) R
    (windowedAnnularGoodRadius hu D S k g ε M) P₀ x
  have hnot : ¬ windowedAnnularGoodRadius hu D S k g ε M y (ρ / 50) := by
    apply not_good_of_mem_ball_witnessRadiusEnvelope (1 / 2) (by norm_num) R
      (windowedAnnularGoodRadius hu D S k g ε M) P₀ x (by positivity) hρR
    · change ρ / 50 < c
      change ρ ≤ c at hρc
      linarith only [hρ, hρc]
    · change dist y x < ((1 / 2 : ℝ≥0) : ℝ) * c
      have hy' : dist y x ≤ ρ / 100 := hy
      change ρ ≤ c at hρc
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      linarith only [hy', hρ, hρc]
  by_contra hn
  apply hnot
  refine ⟨hyD, ?_, ?_⟩
  · intro σ hσ hσS hball
    have hσ' : ρ / 100 ≤ σ := by linarith only [hσ]
    have hno : ¬ (¬ IsQuantitativelySymmetric hu k g y σ ∨
        IsQuantitativelySymmetric hu (k + 1) ε y σ) :=
      fun hbad => hn ⟨σ, hσ', hσS, hball, hbad⟩
    exact ⟨not_not.mp (fun hbad => hno (Or.inl hbad)),
      fun hbad => hno (Or.inr hbad)⟩
  · linarith only [hband, hbg]

end DeGiorgi
end

/-!
# The physical failed query for the same bounded envelope

The cutoff is exactly twice the intermediate
coordinate envelope. Its closed reduced tube and actual original energy give a
failed query on the original source, with unchanged symmetry tolerances and
baseline. No terminal cover or packing is assumed or concluded.
-/

open Set Metric MeasureTheory
open scoped NNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- A high-band physical tube point gives an admissible failed query, with the
same original witness and baseline. This is the actual factor-two change of
coordinates used by the Gram construction, including its closed tube margin. -/
theorem exists_physical_windowed_annular_failure_of_tube_high_band
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (a : E) (k : ℕ) (g ε M : ℝ) (P₀ : Set E)
    {τ ρ b : ℝ} {x y : E}
    (hρ : 0 < ρ) (hρτ : ρ / 100 ≤ τ)
    (hρc : ρ ≤ 2 * witnessRadiusEnvelope (1 / 2) τ
      (windowedAnnularGoodRadius
        (fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0))
        (ball (0 : E) 3) 1 k g ε M) P₀ ((1 / 2 : ℝ) • (x - a)))
    (hy : y ∈ closedBall x (ρ / 100)) (hya : y ∈ ball a 6)
    (hbg : b ≤ g)
    (hband : M - b ≤ regularizedDirichletEnergy hu y (ρ / 50)) :
    ∃ σ : ℝ, ρ / 100 ≤ σ ∧ σ ≤ 2 ∧ ball y σ ⊆ Ω ∧
      (¬ IsQuantitativelySymmetric hu k g y σ ∨
        IsQuantitativelySymmetric hu (k + 1) ε y σ) := by
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let X : E := (1 / 2 : ℝ) • (x - a)
  let Y : E := (1 / 2 : ℝ) • (y - a)
  have hyid : a + (2 : ℝ) • Y = y := by
    simp only [Y, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    abel
  have hdist : dist Y X = (1 / 2 : ℝ) * dist y x := by
    simp only [Y, X, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul]
    norm_num
  have hy' : Y ∈ closedBall X ((ρ / 2) / 100) := by
    change dist Y X ≤ (ρ / 2) / 100
    rw [hdist]
    have hd : dist y x ≤ ρ / 100 := hy
    linarith only [hd]
  have hY : Y ∈ ball (0 : E) 3 := by
    change ‖(1 / 2 : ℝ) • (y - a) - 0‖ < 3
    rw [sub_zero, norm_smul]
    have hd : ‖y - a‖ < 6 := hya
    norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hd]
  have he : regularizedDirichletEnergy hw Y ((ρ / 2) / 50) =
      regularizedDirichletEnergy hu y (ρ / 50) := by
    have hh := regularizedDirichletEnergy_compAddSmul hu a Y
      (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < (ρ / 2) / 50)
    simpa only [hw, hyid, show 2 * ((ρ / 2) / 50) = ρ / 50 by ring] using hh
  obtain ⟨s, hs, hs1, hsource, hfail⟩ :=
    exists_windowed_annular_failure_of_tube_high_band hw (ball (0 : E) 3) 1 k g ε M P₀
      (R := τ) (ρ := ρ / 2) (b := b) (x := X) (y := Y)
      (show 0 < ρ / 2 by positivity) (by linarith only [hρτ])
      (by linarith only [hρc]) hy' hY hbg (by rwa [he])
  have hball : ball y (2 * s) ⊆ Ω := by
    intro z hz
    let Z : E := (1 / 2 : ℝ) • (z - a)
    have hzid : a + (2 : ℝ) • Z = z := by
      simp only [Z, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
      abel
    have hz' : Z ∈ ball Y s := by
      rw [← Metric.preimage_add_smul_ball a Y (by norm_num : (0 : ℝ) < 2) s]
      change a + (2 : ℝ) • Z ∈ ball (a + (2 : ℝ) • Y) (2 * s)
      simpa only [hzid, hyid] using hz
    have hh := hsource hz'
    simpa only [Set.mem_preimage, hzid] using hh
  refine ⟨2 * s, by linarith only [hs], by linarith only [hs1], hball, ?_⟩
  have hk := isQuantitativelySymmetric_compAddSmul_iff hu k g a Y
    (by norm_num : (0 : ℝ) < 2) s
  have hk1 := isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε a Y
    (by norm_num : (0 : ℝ) < 2) s
  rw [hyid] at hk hk1
  rcases hfail with hn | hh
  · exact Or.inl (fun h => hn (hk.mpr h))
  · exact Or.inr (hk1.mp hh)

end DeGiorgi
end
