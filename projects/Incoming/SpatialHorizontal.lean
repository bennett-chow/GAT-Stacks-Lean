/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialEquation
import SpatialInstall

/-! # A horizontal comparison without a separate mesh or scalar law -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


local notation "Sc" => C^∞⟮I, G; ℝ⟯


variable {Λ : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [T2Space S] [CompactSpace S] [BorelSpace S]

open MeasureTheory.RegularMassChart
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

/-- Derive the regular horizontal bound from the compact elliptic
and geometric inputs. The curvature loss uses the real dimension. -/
theorem spatial_horizontal [ConnectedSpace G] [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T : ℝ) (v₀ : S → ℝ) :
    SpatialHorizontal p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T v₀ := by
  unfold SpatialHorizontal
  intro m ε μ K f₀ top stop cv₀ poles center₀ semi₀ classes hj hi baseM baseX norm dim res
    hr sec hd kh pos axes ha dense hp hw hW slope hf inj mk volume agree slices solve
    localEst kk K₀ a₀ hk curv h₀ V _ _ _ P₀ m₀ φ w Q model init lim times bound conc
    recenter high pole strict means path law start
  have hb := top.trans stop
  have pw (x : Ω) : 0 < W x := by
    rw [hw]
    exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp x i) _)
  have cw : Continuous W := by
    have eq : W = fun x => Real.exp (Real.log (W x)) := funext fun x => (Real.exp_log (pw x)).symm
    rw [eq]
    exact Real.continuous_exp.comp hW.continuous
  obtain ⟨aff, sm, sem⟩ := spatial_equation Ω C H e A χ h W σ b φ w Q center₀
    (fun x => (semi₀ x).1) (fun t ht =>
      ⟨(slices t ht).1, (slices t ht).2.1, (slices t ht).2.2.1⟩)
    pw cw mk volume hb times path law
  rw [init] at sm sem
  obtain ⟨steps, initial, smooth⟩ := spatial_install p base b₀ b₁ j i pt z d h P Y D a q k f Ω
    W C H e A χ L σ b T v₀ stop hb cv₀ poles center₀ sm sem classes hj hi baseM baseX norm
    dim res hr sec hd kh pos axes ha dense hp hw hW slope hf inj mk volume agree slices
    solve localEst V P₀ m₀ model
  have data : CentralData C H V L σ μ (spatialLog Ω e h W) P₀ m₀ T b φ w := by
    obtain ⟨p₀, mix, weak⟩ := means
    exact ⟨top, stop, lim, times, bound, conc, aff, recenter, semi₀, high, pole, steps,
      strict, p₀, v₀, mix, cv₀, init, initial, weak, sm, sem⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hd]; omega)
  have inside (t) (ht : t ∈ Ioc 0 T) : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans_lt stop⟩
  rw [← init] at smooth
  exact central_horizontal Ω C H e k f L kk hf inj K₀ a₀ hk curv h₀ Module.finrank_pos
    (h.restrictOpen Ω) (kahler_open h kh Ω) W pw hW A χ slope T b poles
    (fun t ht => ⟨(slices t (inside t ht)).1, (slices t (inside t ht)).2.1⟩) V σ
    (spatialLog Ω e h W) P₀ m₀ φ w Q data smooth
    (fun t ht => path t ⟨ht.1, ht.2.trans_lt stop⟩) (fun t ht => law t (inside t ht)) start


end MMPCheck.Projective
end
