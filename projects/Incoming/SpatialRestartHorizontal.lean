/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialRestartInputs
import SpatialReset
import SpatialStart
import SpatialPositiveHorizontal
import SpatialDensityOnModel

/-! # From the incoming terminal data to a uniform outgoing tensor bound -/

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

open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

/-- Derive the horizontal estimate on the comparison open, keeping
the two volume measures, the incoming time length and the positive
restart time interval separate. -/
theorem spatial_restart_horizontal.{w} [ConnectedSpace G] [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (base : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (P Y : Form E G 2) (D : ι → Sc) (a : ι → ℝ)
    (q : Sc) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω] (W : Ω → ℝ)
    (C : RegularMassChart Ω S n)
    (H : Ω → Matrix κ κ ℂ) (e : Ω → Module.Basis κ ℂ E) (A χ : Form E Ω 2)
    (L : ℝ → Λ → Real.LeviMean S) (σ : Measure Ω) (b T β : ℝ) (v₀ : S → ℝ) :
    SpatialRestartHorizontal.{_,_,_,_,_,_,w,_}
      p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ b T β
      v₀ := by
  unfold SpatialRestartHorizontal
  intro m ε μ K f₀ top twice endTime cv₀ origin family center₀ symm₀ closed semi
    hj hi baseM baseX norm dim res hr hin him hd kh pos axes ha dense hp hw hW slope
    hf inj mk volume agree slices seeds ν prob inv data kk K₀ a₀ hk curv h₀ target V _ _ _
    P₀ m₀ φ Q model sol strict H₀ g₀ m₁ τ r c C₀ term trace
  have stop : T < b := by linarith
  have hb := top.trans stop
  have ntr : Nontrivial E := (Module.finrank_pos_iff_of_free ℂ E).mp (by omega)
  have : IsProper (baseℂ b₁) := (native_disc_marking_pointgrading b₁).2.2.2.2.1
  have : IsProper base := by rw [← baseX]; infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace base
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian base
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hn : Nonempty Ω := dense.nonempty.to_subtype
  obtain ⟨sec, _, classes, _⟩ := spatial_prescribed_classes p base b₀ b₁ j i pt Ω h P Y b
    baseM baseX hin hr him kh (top.trans stop) hn closed semi family
  have floors := spatial_target_floor P Y k f a₀ b h₀ target
    (fun s hs => (classes s ⟨hs.1.le,hs.2⟩).2)
  have agree₀ (x : Ω) (v : E) : P x.val ![v,J x.val v] = A x ![v,J x v] := by
    simpa using agree 0 ⟨le_rfl,hb⟩ x v
  obtain ⟨hc,herm,⟨u,rep,form⟩,init⟩ :=
    spatial_start Ω A τ H₀ g₀ m₁ (v₀ ∘ C.inclusion) r c C₀ P k f a₀ term hf agree₀ target
  obtain ⟨ψ,Q',zero,qzero,same,sol',lim⟩ := spatial_reset Ω A χ μ φ Q β u g₀ sol
    (by rw [rep]; exact trace)
  have jets : canonicalFundamentalForm (Q' 0) = A + manifoldDdc J _ (ψ 0).contMDiff := by
    rw [qzero,zero]
    exact form
  have start (x : Ω) (v : E) : c * a₀ * SchwarzPotential.pullbackValue k f₀ x v ≤
      (Q' 0).inner x v v := qzero.symm ▸ init x v
  have out : ∀ t ∈ Ioc 0 T, 2 * K₀ * t < c * a₀ / Module.finrank ℝ E →
      ∀ x v, (c * a₀ / Module.finrank ℝ E - 2 * K₀ * t) *
        SchwarzPotential.pullbackValue k f₀ x v ≤ (Q' t).inner x v v := by
    refine spatial_positive_horizontal p base b₀ b₁ j i pt z d h P Y D a q k f Ω W C H e A χ L σ
      b T β v₀ top twice endTime cv₀ origin family center₀ symm₀ closed semi hj hi baseM baseX
      norm dim res hr hin him hd kh pos axes ha dense hp hw hW slope hf inj mk volume agree ?_
      seeds ν prob inv data kk K₀ (c * a₀) hk curv (mul_pos hc h₀) V P₀ m₀ ψ Q' model
      (by rw [zero]; exact rep) lim sol' (qzero.symm ▸ herm) jets ?_ start
    · intro t ht
      obtain ⟨cent,cl,hm,geom⟩ := slices t ht
      have low := floors t ht
      have emb := (spatial_model_open Ω (C.atTime H t) (L t) σ V _ _ (model t ht)).1
      have high := spatial_density_on_model p base b₁ i pt Ω h P Y D a q W d k f
        (C.atTime H t).inclusion b t baseX hr sec kh family ht hd axes ha dense hp hw hf inj
        low emb.measurableEmbedding
      exact ⟨cent,cl,hm,spatial_class_transfer Ω (C.atTime H t) σ μ (P + t • Y) high geom,low⟩
    · intro s hs
      rw [(same s hs.1.ne').1]
      exact strict s hs
  have exactBound : ∀ t ∈ Ioc 0 T, 2 * K₀ * t < c * a₀ / Module.finrank ℝ E →
      ∀ x v, (c * a₀ / Module.finrank ℝ E - 2 * K₀ * t) *
        SchwarzPotential.pullbackValue k f₀ x v ≤ (Q t).inner x v v := by
    intro t ht
    rw [← (same t ht.1.ne').2]
    exact out t ht
  have hn' : 0 < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos_iff_of_free ℝ E).mpr (by infer_instance)
  let δ := c * a₀ / Module.finrank ℝ E / 2
  have hd' : 0 < δ := half_pos (div_pos (mul_pos hc h₀) hn')
  refine ⟨exactBound,δ,hd',?_⟩
  have lim₀ : Tendsto (fun t : ℝ => 2 * K₀ * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * K₀)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0 : ℝ))))
  filter_upwards [Ioc_mem_nhdsGT top,lim₀.eventually (gt_mem_nhds hd')] with t ht small
  have enough : δ ≤ c * a₀ / Module.finrank ℝ E - 2 * K₀ * t := by
    unfold δ at *
    linarith
  intro x v
  have short := sub_pos.mp (hd'.trans_le enough)
  exact (mul_le_mul_of_nonneg_right enough (metric_inner_self_nonneg k _ _)).trans
    (exactBound t ht short x v)


end MMPCheck.Projective
end
