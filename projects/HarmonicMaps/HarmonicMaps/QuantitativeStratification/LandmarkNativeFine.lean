/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.LandmarkNativeFit
import HarmonicMaps.QuantitativeStratification.LandmarkNativeStopping
import HarmonicMaps.Geometry.Riemannian.SignedDistanceCoordinates
import Mathlib.LinearAlgebra.AffineSpace.Pointwise

/-! # Actual native fine planes in fixed landmark coordinates

Source: working2026-10-30-v208, Chapter9, actual native fine planes.
The same witness-radius envelope and native root-measure selector are reused.

The native chart family is chosen before the original map, its weak witnesses
before every envelope query, and each Gram plane before every sampling measure.
The same supplied root chart, original energy and literal coordinate map occur
throughout. A nonstrict envelope query retains its buffered radius q; its lower
energy certificate is at lam*q, not at lam*r.

The new argument is only the choice-family assembly and affine incidence. The
root-measure fit is the unchanged continuation of the existing native selector.
This is not an annular family or a proof of coherence between different queries.
-/

open Bundle Manifold Set Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal Pointwise

noncomputable section
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

private theorem native_fine_anchor_norm_le
    {V : Type*} [NormedAddCommGroup V] (b : V)
    (k : ℕ) {lam r H δ ε : ℝ} (hlam : 0 < lam) (hr : 0 < r)
    (hε : 0 < ε)
    (hanchor : ‖b‖ ^ 2 ≤
      12 * ((k : ℝ) + 1) * δ * (lam * (H * r)) ^ 2 / ε)
    (hbudget : 768 * ((k : ℝ) + 1) * H ^ 2 * δ ≤ ε) :
    ‖b‖ ≤ lam * r / 8 := by
  have ha := (le_div_iff₀ hε).mp hanchor
  have hb := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (lam * r))
  have hh : 64 * ‖b‖ ^ 2 * ε ≤ ε * (lam * r) ^ 2 := by
    calc
      _ ≤ 64 * (12 * ((k : ℝ) + 1) * δ * (lam * (H * r)) ^ 2) := by
        nlinarith only [ha]
      _ = (768 * ((k : ℝ) + 1) * H ^ 2 * δ) * (lam * r) ^ 2 := by
        ring
      _ ≤ ε * (lam * r) ^ 2 := hb
  have hs : ‖b‖ ^ 2 ≤ (lam * r / 8) ^ 2 := by
    apply (mul_le_mul_iff_left₀ hε).mp
    nlinarith only [hh]
  exact (sq_le_sq₀ (norm_nonneg b) (by positivity)).mp hs

private theorem native_fine_normalized_anchor_dist_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v b : V) (B : V →L[ℝ] V) {lam r : ℝ}
    (hlam : 0 < lam) (hB : ‖B b‖ ≤ 2 * ‖b‖)
    (hb : ‖b‖ ≤ lam * r / 8) :
    dist (lam⁻¹ • (v + B b)) (lam⁻¹ • v) ≤ r / 4 := by
  rw [dist_eq_norm, ← smul_sub, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  calc
    _ ≤ lam⁻¹ * (2 * (lam * r / 8)) :=
      mul_le_mul_of_nonneg_left (hB.trans (by linarith only [hb]))
        (inv_nonneg.mpr hlam.le)
    _ = (lam⁻¹ * lam) * (r / 4) := by ring
    _ = r / 4 := by rw [inv_mul_cancel₀ hlam.ne', one_mul]

variable {d : ℕ} {Hmodel : Type*} [TopologicalSpace Hmodel]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) Hmodel} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hmodel M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The genuine native Gram selector supplies fine planes for every nonstrict
query of the actual landmark stopping envelope. The candidate centers are the
entire original unit ball intersected with the root conditioning window.

The normalized plane meets the query ball at the explicitly retained mapped
normal anchor. Its rank, minimization property, native score and original
root-measure fit all belong to that same plane. No Euclidean stationarity,
root weak witness, fitted-energy hypothesis or pre-existing family is assumed. -/
theorem exists_landmark_native_fine_planes
    (g : SmoothRiemannianMetric I M) (p₀ : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p₀ 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ (2 : ℕ))
    (hd : 0 < d) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ : ℝ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let cJac : ℝ := (159 / 160 : ℝ) ^ d
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
    let Φ := signedSquaredDistanceCoordinates g p a
    let Hbound : ℝ := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ (2 : ℕ) * a
    let Candidate := {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
      x.val ∈ riemannianBallOf g p
        (a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E))))}
    ∀ (Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hΘU : Θ.source ⊆ U),
      EqOn Θ Φ Θ.source →
    ∃ Ψ : Candidate → PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      (∀ x, (Ψ x).source = ball (0 : E) (2 * ρ) ∧
        (Ψ x).target = Subtype.val ⁻¹' riemannianBallOf g x.val.val (2 * ρ) ∧
        (∀ z ∈ (Ψ x).source, (Ψ x z : M) = framedExpMap g x.val.val z) ∧
        (∀ z ∈ (Ψ x).source, mfderiv 𝓘(ℝ, E) I (Ψ x) z =
          mfderiv 𝓘(ℝ, E) I (framedExpMap g x.val.val) z)) ∧
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j)),
      ∃ hv : ∀ x j, DeGiorgi.MemW1pWitness 2
          (fun z => u (Ψ x z) j) (Ψ x).source,
        (∀ x j z i, (hv x j).weakGrad z i = (g.restrictOpen U).inner (Ψ x z)
          ((hu j).weakGrad (Ψ x z))
            (mfderiv 𝓘(ℝ, E) I (Ψ x) z (EuclideanSpace.single i 1))) ∧
        ∀ (_ : IsIntrinsicDomainStationary hu)
          (lam : ℝ), 0 < lam → ∀ (k : ℕ), k < d →
        ∀ (δ ε Mbase cap S H : ℝ), 0 ≤ δ → 0 < ε → 0 < cap →
          cap ≤ 2 * S → lam * cap ≤ ρ → lam * S ≤ ρ → 1 ≤ H →
          768 * ((k : ℝ) + 1) * H ^ (2 : ℕ) * δ ≤ ε →
        let Good := landmarkNativeGoodRadius
          g p₀ p U a lam ρ S K k δ ε Mbase hu Ψ hv
        ∀ F : Set E,
        let c := witnessRadiusEnvelope (1 / 2) cap Good F
        ∀ y r, 0 < r → r < cap → c y ≤ r → H * r ≤ S →
          4 * (lam * (H * r)) ≤ ρ → lam * (H * r) ≤ a / 16 →
        let q := if c y < r then r else min (3 * r / 2) ((r + cap) / 2)
        let ell : ℝ := lam * (H * r)
        r ≤ q ∧ q < cap ∧ q ≤ 3 * r / 2 ∧
        ∃ (x : Candidate) (P : Submodule ℝ E) (b : E),
          let Bx : E →L[ℝ] E :=
            (mvfderiv I Φ x.val.val).comp
              (normalFrame g x.val.val).toContinuousLinearMap
          let Ax : E →ᵃ[ℝ] E :=
            AffineMap.const ℝ E (Φ x.val.val) + Bx.toLinearMap.toAffineMap
          let L := lam⁻¹ • ((AffineSubspace.mk' b P).map Ax)
          Good (lam⁻¹ • Φ x.val.val) q ∧
          dist (lam⁻¹ • Φ x.val.val) y < q / 2 ∧
          Mbase - δ ≤ correctedIntrinsicDirichletEnergy hu x.val K (lam * q) ∧
          Module.finrank ℝ P = k ∧
          (∀ P' : Submodule ℝ E, Module.finrank ℝ P' = k →
            (∫ v in ball (0 : E) ell, DeGiorgi.weakTangentialEnergyDensity (hv x) P v) ≤
              ∫ v in ball (0 : E) ell,
                DeGiorgi.weakTangentialEnergyDensity (hv x) P' v) ∧
          b ∈ Pᗮ ∧ DeGiorgi.weakSymmetryEnergy (hv x) P 0 ell < 7 * δ ∧
          ‖b‖ ^ (2 : ℕ) ≤ 12 * ((k : ℝ) + 1) * δ * ell ^ (2 : ℕ) / ε ∧
          ‖b‖ ≤ lam * r / 8 ∧
          (∀ v : E, ‖v‖ / 2 ≤ ‖Bx v‖ ∧ ‖Bx v‖ ≤ 2 * ‖v‖) ∧
          Function.Bijective Bx ∧ Module.finrank ℝ L.direction = k ∧
          dist (lam⁻¹ • Ax b) (lam⁻¹ • Φ x.val.val) ≤ r / 4 ∧
          lam⁻¹ • Ax b ∈ (L : Set E) ∩ ball y r ∧
          ∀ {Λ : ℝ},
          (∫ v in riemannianBallOf g p₀ 2,
            ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) v
              ∂riemannianVolumeMeasure I M g) ≤ Λ →
          let m : ℝ := (d : ℝ)
          let M₀ : ℝ := Real.exp ((m + (2 : ℝ)) * K ^ (2 : ℕ) * ρ ^ (2 : ℕ) / 2) *
            ρ ^ ((2 : ℝ) - m) * Λ
          let C : ℝ := ε * volume.real (ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
          let D : ℝ := (2 / cJac) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
          let E₀ : ℝ := (8 / (3 * cJac)) * (46 / 15 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (m - (2 : ℝ))
          ∀ (μ : Measure E) (T : Set E) (_ : MeasurableSet T)
            (hTtarget : T ⊆ Θ.target),
            Θ.symm '' T ⊆ riemannianBallOf g x.val.val ell →
            let invT : T → U := fun v =>
              ⟨Θ.symm v, hΘU (Θ.map_target (hTtarget v.property))⟩
            (∫⁻ w, ENNReal.ofReal (infDist w
                ((AffineSubspace.mk' b P).map Ax : Set E) ^ (2 : ℕ)) ∂(μ.restrict T)) ≤
              ENNReal.ofReal (8 : ℝ) *
                (ENNReal.ofReal ((C⁻¹ * D) * ell ^ (2 : ℕ)) *
                    (∫⁻ v : T, ENNReal.ofReal
                      (correctedIntrinsicDirichletEnergy hu (invT v) K (4 * ell) -
                        correctedIntrinsicDirichletEnergy hu (invT v) K (2 * ell))
                        ∂(μ.comap (Subtype.val : T → E))) +
                  ENNReal.ofReal ((C⁻¹ * E₀) * M₀ * K ^ (4 : ℕ) * ell ^ (6 : ℕ)) * μ T) +
                ENNReal.ofReal (Hbound ^ (2 : ℕ) * ell ^ (4 : ℕ) / 2) * μ T := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let cJac := (159 / 160 : ℝ) ^ d
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let Φ := signedSquaredDistanceCoordinates g p a
  let Hbound := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a
  let Candidate := {x : U // x.val ∈ riemannianBallOf g p₀ 1 ∧
    x.val ∈ riemannianBallOf g p
      (a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E))))}
  change ∀ (Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hΘU : Θ.source ⊆ U),
    EqOn Θ Φ Θ.source → _
  intro Θ hΘU hΘΦ
  have hcharts (x : Candidate) :=
    exists_uniform_open_normal_chart_landmark_plane_fit_for_root_measure_of_symmetry
      g p₀ U hBU hK hι hinj hsec hd p hp a ha haρ x.val
        x.property.1 x.property.2 Θ hΘU hΘΦ
  choose Ψ hsrc htgt hval hdiff hmaps using hcharts
  refine ⟨Ψ, fun x => ⟨hsrc x, htgt x, hval x, hdiff x⟩, ?_⟩
  intro n u hu
  choose hv hgrad hplanes using fun x : Candidate => hmaps x hu
  refine ⟨hv, hgrad, ?_⟩
  intro hstationary lam hlam k hk δ ε Mbase cap S H hδ hε hcap hcapS hcapρ hSρ hH
    hbudget
  let Good := landmarkNativeGoodRadius g p₀ p U a lam ρ S K k δ ε Mbase hu Ψ hv
  have hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 cap) :=
    (landmark_native_stopping_envelope g p₀ p U hBU hK hι hinj hsec
      a lam hlam k δ ε Mbase Ψ hu hv hstationary cap S hcap hcapS hcapρ hSρ).1
  change ∀ F : Set E, _
  intro F
  let c := witnessRadiusEnvelope (1 / 2) cap Good F
  change ∀ y r, 0 < r → r < cap → c y ≤ r → H * r ≤ S →
    4 * (lam * (H * r)) ≤ ρ → lam * (H * r) ≤ a / 16 → _
  intro y r hr hrcap hcy hHrS hellρ hella
  let q := if c y < r then r else min (3 * r / 2) ((r + cap) / 2)
  let ell := lam * (H * r)
  have hell : 0 < ell := mul_pos hlam (mul_pos (by linarith only [hH]) hr)
  obtain ⟨hrq, hqcap, hqbound, z, hzy, hgood⟩ :=
    exists_witness_of_witnessRadiusEnvelope_le
      (1 / 2) (by norm_num) cap Good hmono F hr hrcap hcy
  change r ≤ q at hrq
  change q < cap at hqcap
  change q ≤ 3 * r / 2 at hqbound
  change dist z y < ((1 / 2 : ℝ≥0) : ℝ) * q at hzy
  change Good z q at hgood
  rcases hgood with ⟨x, hz, hxsrc, hxtgt, hxval, hxgrad, hband, he⟩
  have hg : Good (lam⁻¹ • Φ x.val.val) q :=
    ⟨x, rfl, hxsrc, hxtgt, hxval, hxgrad, hband, he⟩
  have hcenter : dist (lam⁻¹ • Φ x.val.val) y < q / 2 := by
    rw [hz] at hzy
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      div_mul_eq_mul_div, one_mul] using hzy
  have hHr : q / 2 ≤ H * r := by
    have hh := mul_le_mul_of_nonneg_right hH hr.le
    nlinarith only [hqbound, hr, hh]
  have hsource : ball (0 : E) ell ⊆ (Ψ x).source := by
    rw [hsrc x]
    exact ball_subset_ball (by linarith only [hell, hellρ])
  obtain ⟨hpositive, hnegative⟩ := hband (H * r) hHr hHrS hsource
  have hHsq : 1 ≤ H ^ 2 := by nlinarith only [hH]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hprod : 1 ≤ ((k : ℝ) + 1) * H ^ 2 :=
    one_le_mul_of_one_le_of_one_le hk1 hHsq
  have hδprod := mul_le_mul_of_nonneg_right hprod hδ
  have hselector : 2 * (ell / ell) ^ d * δ ≤ ε / 4 := by
    rw [div_self hell.ne', one_pow, mul_one]
    nlinarith only [hδ, hδprod, hbudget]
  obtain ⟨P, b, hP, hmin, hbperp, hscore, hanchor, hrank, hfit⟩ :=
    hplanes x hell hellρ hella hk hε le_rfl hpositive hnegative hselector
  have hscore' : DeGiorgi.weakSymmetryEnergy (hv x) P 0 ell < 7 * δ := by
    simpa only [div_self hell.ne', one_pow, mul_one] using hscore
  have hanchor' : ‖b‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * δ * ell ^ 2 / ε := by
    simpa only [div_self hell.ne', one_pow, mul_one] using hanchor
  have hbn : ‖b‖ ≤ lam * r / 8 :=
    native_fine_anchor_norm_le b k hlam hr hε hanchor' hbudget
  let Bx : E →L[ℝ] E :=
    (mvfderiv I Φ x.val.val).comp (normalFrame g x.val.val).toContinuousLinearMap
  let Ax : E →ᵃ[ℝ] E :=
    AffineMap.const ℝ E (Φ x.val.val) + Bx.toLinearMap.toAffineMap
  let L := lam⁻¹ • ((AffineSubspace.mk' b P).map Ax)
  obtain ⟨hBn, hBij⟩ := signedSquaredDistanceCoordinates_linear_parts_conditioned
    g p₀ hK hι hinj hsec p hp a ha haρ x.val.val x.property.2
  have hAx (v : E) : Ax v = Φ x.val.val + Bx v := rfl
  have hdist : dist (lam⁻¹ • Ax b) (lam⁻¹ • Φ x.val.val) ≤ r / 4 := by
    rw [hAx]
    exact native_fine_normalized_anchor_dist_le (Φ x.val.val) b Bx
      hlam (hBn b).2 hbn
  have hLrank : Module.finrank ℝ L.direction = k := by
    change Module.finrank ℝ
      (lam⁻¹ • ((AffineSubspace.mk' b P).map Ax)).direction = k
    rw [AffineSubspace.direction_smul (inv_ne_zero hlam.ne')]
    exact hrank
  have hmem : lam⁻¹ • Ax b ∈ (L : Set E) ∩ ball y r := by
    constructor
    · apply (AffineSubspace.smul_mem_smul_iff₀ (inv_ne_zero hlam.ne')).mpr
      exact AffineSubspace.mem_map_of_mem Ax (AffineSubspace.self_mem_mk' b P)
    · rw [mem_ball]
      have ht := dist_triangle (lam⁻¹ • Ax b) (lam⁻¹ • Φ x.val.val) y
      linarith only [ht, hdist, hcenter, hqbound]
  refine ⟨hrq, hqcap, hqbound, x, P, b, hg, hcenter, he, hP, hmin,
    hbperp, hscore', hanchor', hbn, hBn, hBij, hLrank, hdist, hmem, ?_⟩
  intro Λ henergy
  exact hfit hstationary henergy

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
