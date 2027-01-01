/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ComparisonCutoffs

/-! # Uniform core constants and slice cutoffs from the same restart

The core estimate follows BallInputSobolev on the transferred density.
Use the original potential for each cutoff and the corrected potential
for the compact segment estimate.
-/

open Set Filter MeasureTheory Manifold Bundle
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- One incoming power suffices. The cutoff on a fixed positive slice
uses exactly the pole for that time in the comparison family. -/
theorem comparison_sobolev (h : SmoothRiemannianMetric II M) : ComparisonSobolev h := by
  intro hh Ω _ hne hfull W p hp hw hwc hwpos A B ha hb hsa hsb hV hU
    g χ F U b T hT hinit ε hε trace hkg j₀ P hend hω poles hdom
  have fac (t : ℝ) :
      P A - (2 * t) • ((-(1 / 2 : ℝ)) • χ) = P A + t • χ := by module
  obtain ⟨φ, L, hL, hslice⟩ := outgoing_sobolev_gauge Ω A B ((-(1 / 2 : ℝ)) • χ) g
    (fun t x => F t x) U b T hT hinit ε hε trace (fun t _ => (F t).contMDiff) hkg
    (by change P B = _; rw [← fac T] at hend; exact hend)
    (fun t ht => by have eq := hω t ht; rw [← fac t] at eq; exact eq)
  obtain ⟨R₀, hR₀⟩ := isCompact_univ.exists_bound_of_continuousOn hinit.continuousOn
  obtain ⟨c, hc, hfinite, hmajor⟩ := hdom
  let j := (Subtype.val : Ω → M)
  let R := canonicalFundamentalForm h
  let ν := riemannianVolumeMeasure II M h
  let μ := (ν univ)⁻¹ • ν
  let ρ := ν.real univ
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hμ : μ.IsOpenPosMeasure :=
    Measure.isOpenPosMeasure_smul ν (ENNReal.inv_ne_zero.mpr (measure_ne_top ν univ))
  have hμ₁ : IsProbabilityMeasure μ := by
    have hν : ν univ ≠ 0 := NeZero.ne _
    exact ⟨by rw [show μ = (ν univ)⁻¹ • ν from rfl, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hν (measure_ne_top ν univ)]⟩
  obtain ⟨h11, hpos, hrec, hbound⟩ := native_disc_class_bounds h isCompact_univ hh
  obtain ⟨D, _, hupper⟩ := hbound A B ha hb
  obtain ⟨hρ, K, hK, hv⟩ := native_disc_normalized_volume h isCompact_univ hh.1 Ω hne
    hfull W p (2 * Real.log c) hw hwpos
  obtain ⟨δ, hδ, hmass⟩ := native_disc_segment_mass R isCompact_univ h11 hpos μ
    inferInstance hμ ρ A B hρ ha.2 hb.2 hsa hsb hV hU
  let n : ℝ := Module.finrank ℂ E
  have hdim : 1 ≤ n := by
    have h₁ : 1 ≤ Module.finrank ℂ E := Module.finrank_pos
    dsimp only [n]
    exact_mod_cast h₁
  let d := 2 * n
  have hd : 1 < d := by
    dsimp only [d]
    linarith only [hdim]
  let Q := d / (d - 1)
  have hQ : 1 < Q := (one_lt_div (sub_pos.mpr hd)).mpr (sub_lt_self d one_pos)
  have hpow : 1 - 1 / Q = 1 / d := by
    have hd₀ := zero_lt_one.trans hd
    have hd' := sub_pos.mpr hd
    dsimp only [Q]
    field_simp
    ring
  have hs := native_moment_sobolev R j h11 hpos K L δ Q p (Real.conjExponent p) D
    (Real.HolderConjugate.conjExponent hp) (zero_lt_one.trans_le hdim) hK hL hδ hQ hpow.le
  rw [hrec h11 hpos] at hs
  obtain ⟨_, _, _, S, _, _, _, hS, hsob⟩ := hs
  refine ⟨S, Q, hS, hQ, ?_⟩
  have ht₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hslice, hmajor, trace, ht₀, (gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds]
    with t hdata ht ht₁ ht' htT
  obtain ⟨hφ, hg, hform⟩ := hdata
  have hfin := isFiniteMeasure_of_le _ ht
  have hFt (x : Ω) : |F t x| ≤ ε t + R₀ := by
    have hx := hR₀ (x : M) (mem_univ _)
    rw [Real.norm_eq_abs] at hx
    calc
      |F t x| = |F t x - U x + U x| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (ht₁ x) hx)
  refine ⟨comparison_cutoffs (g t) hg hfin (P A) χ T t ⟨ht', htT⟩ poles
    (F t) _ hFt (hω t ⟨ht', htT⟩), ?_⟩
  have hratio := outgoing_density_of_domination (h.restrictOpen Ω) (g t)
    (fun x : Ω => W x) hwc hwpos c hc ht
  obtain ⟨f, hfn, _, hmem, hKf, hsmooth, hmap, hvol⟩ := hv (g t) hg.1 hratio
  let θ := (1 - t / T) • A + (t / T) • B
  have hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j := contMDiff_subtype_val
  have hi (x : Ω) : Function.Injective (mfderiv II II j x) := by
    intro u v he
    simp only [j, mfderiv_subtype_val_apply] at he
    exact he
  refine (hsob θ (g t) hj Subtype.val_injective Ω.isOpen.isOpenMap_subtype_val hi
    ρ f (φ t) hφ hg hform hρ hfn hmem hKf hsmooth hmap hvol ?_).2.2
  have htT' : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht'.le hT.le, (div_le_one hT).mpr htT.le⟩
  obtain ⟨hu, _⟩ := hupper T hT t ⟨ht'.le, htT.le⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with ε he he'
  obtain ⟨hr, hpositive, hm, hlow⟩ := hmass _ htT' ε he
  obtain ⟨hup, hcl⟩ := hu ε ⟨le_of_lt he, le_of_lt he'⟩
  exact ⟨hm, hr, hpositive, hup, hcl, hlow⟩

end MMPCheck.Projective
