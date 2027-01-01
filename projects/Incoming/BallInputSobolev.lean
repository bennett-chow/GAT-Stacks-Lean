/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of Peng Lu's uniform core Sobolev proof.
-/
import BallInputGauge
import BallInputKlt
import BallInputTrace
import BallInputDensity
import OutgoingBalls
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClassBounds
import OriginalDiscLowerMassSources
import OriginalChartPowerSources

/-! # Uniform Sobolev constants from the incoming density

Use the common resolution and its actual Riemannian volume as the reference.
The upper bound relative to the incoming density holds right down to the
restart. Neither the pole coefficient nor the slab comparison constant is
used to choose the Sobolev constant.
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

/-- A single multiple of the incoming density controls every outgoing slice.
The compactly supported inequality and vanishing energy cutoffs are deduced
on exactly the open set on which this comparison is given. -/
theorem outgoing_sobolev_of_domination (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω] (hne : Nonempty Ω)
    (W Jac : M → ℝ) {N m : ℕ} {u : Fin N → (Fin m → ℂ) → M} {α β : Fin N → Fin m → ℝ}
    (atlas : HasKltCharts (riemannianVolumeMeasure II M h) W Jac u α β)
    (keep : ∀ k z, (∀ i, 0 < ‖z i‖ ∧ ‖z i‖ < 1) → u k z ∈ Ω)
    (hwc : Continuous fun x : Ω => W x) (hwpos : ∀ x : Ω, 0 < W x)
    (A B : Form E M 2) (ha : IsClosedReal11 A) (hb : IsClosedReal11 B)
    (hsa : ∀ y, SemiposAt A y) (hsb : ∀ y, SemiposAt B y)
    (hV : ∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt A y)
    (hU : ∃ V : Set M, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, PosAt B y)
    (g : ℝ → SmoothRiemannianMetric II Ω) (ρplus : Form E Ω 2) (F : ℝ → Ω → ℝ)
    (U : M → ℝ) (b₁ : C^∞⟮II, M; ℝ⟯) (T : ℝ) (hT : 0 < T)
    (hinit : Continuous U) (ε : ℝ → ℝ) (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (trace : ∀ᶠ t in 𝓝[>] 0, ∀ x : Ω, |F t x - U x| ≤ ε t)
    (smooth : ∀ t ∈ Ioo 0 T, ContMDiff II 𝓘(ℝ) ∞ (F t))
    (hkg : ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t))
    (hend : let j := (Subtype.val : Ω → M)
            let R := fun w : Form E M 2 => DifferentialForm.pullback j contMDiff_subtype_val w
            R B = R A - (2 * T) • ρplus +
              manifoldDdc J (b₁ ∘ j) (b₁.contMDiff.comp contMDiff_subtype_val))
    (hω : ∀ t (ht : t ∈ Ioo 0 T), canonicalFundamentalForm (g t) =
      DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val A -
        (2 * t) • ρplus + manifoldDdc J (F t) (smooth t ht))
    (H : Form E Ω 2) (ℓ : Ω → ℝ) (hl : ContMDiff II 𝓘(ℝ) ∞ ℓ)
    (hn : ∀ x, ℓ x ≤ 0) (hk : ∀ z : ℝ, IsCompact {x | z ≤ ℓ x})
    {C : ℝ} (hC : 0 ≤ C) (hlog : ∀ x, SemiposAt (manifoldDdc J ℓ hl + C • H) x)
    (hslab : ∀ a t, 0 < a → a < t → t < T → ∃ d : ℝ, 0 < d ∧
      ∀ s ∈ Ioc a t, ∀ x, SemiposAt (canonicalFundamentalForm (g s) - d • H) x)
    (hdom : let τ := (riemannianVolumeMeasure II Ω (h.restrictOpen Ω)).withDensity
              (fun x : Ω => ENNReal.ofReal (W x))
            ∃ c : ℝ, 0 < c ∧ IsFiniteMeasure (ENNReal.ofReal c • τ) ∧
              ∀ᶠ t in 𝓝[>] (0 : ℝ),
                riemannianVolumeMeasure II Ω (g t) ≤ ENNReal.ofReal c • τ) :
    ∃ S Q : ℝ, 0 < S ∧ 1 < Q ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), OutgoingSobolev (g t) S Q := by
  obtain ⟨φ, L, hL, hslice⟩ := outgoing_sobolev_gauge Ω A B ρplus g F U b₁ T hT hinit ε hε
    trace smooth hkg hend hω
  obtain ⟨hfull, p, hp, hw⟩ := resolution_density_of_klt atlas Ω.isOpen.measurableSet keep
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
  filter_upwards [hslice, hmajor, ht₀, (gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds]
    with t hdata ht ht' htT
  obtain ⟨hφ, hg, hform⟩ := hdata
  have hfin := isFiniteMeasure_of_le _ ht
  obtain ⟨a, ha', hat⟩ := exists_between ht'
  obtain ⟨b, hb', hlower⟩ := hslab a t ha' hat htT
  refine ⟨outgoing_cutoffs_of_slab (g t) hg hfin H ℓ hl hn hk hC hb' hlog
    (hlower t ⟨hat, le_rfl⟩), ?_⟩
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
