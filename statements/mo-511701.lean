import Mathlib

/-!
# Pointwise hinge comparison and local Alexandrov curvature bounds

Source: https://mathoverflow.net/questions/511701
Credit: @xiaoxiongx0805-lgtm

We use the four-point definition of locally CBB from Alexander, Kapovitch and
Petrunin, *Alexandrov Geometry: Foundations*, Definitions 8.1 and 8.2.
The endpoint parameter zero is excluded when taking a comparison angle,
since the corresponding side of the comparison triangle has length zero.
-/

namespace OMA.S_mo_511701

open Filter Set
open scoped ENNReal NNReal Topology

/-- The distance is the infimum of lengths of continuous paths. -/
def IsLengthMetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y : X) (ε : ℝ≥0), 0 < ε →
    ∃ γ : Path x y, eVariationOn (fun t : unitInterval => γ t) univ < edist x y + ε

/-- A nonconstant geodesic segment parametrized by distance from its start. -/
structure Segment {X : Type*} [MetricSpace X] (p : X) where
  length : ℝ
  length_pos : 0 < length
  point : ℝ → X
  start : point 0 = p
  distance_eq : ∀ s ∈ Icc 0 length, ∀ t ∈ Icc 0 length,
    dist (point s) (point t) = |s - t|

/-- The model angle at `p` is defined for nonzero adjacent sides and, in
positive curvature, for triangles of perimeter less than the model great circle. -/
def ComparisonAngleDefined {X : Type*} [MetricSpace X] (κ : ℝ) (p x y : X) : Prop :=
  p ≠ x ∧ p ≠ y ∧ (0 < κ →
    dist p x + dist p y + dist x y < 2 * Real.pi / Real.sqrt κ)

/-- The angle in the constant-curvature model, by the corresponding cosine law.
This is used at triples satisfying `ComparisonAngleDefined`. -/
noncomputable def comparisonAngle {X : Type*} [MetricSpace X] (κ : ℝ) (p x y : X) : ℝ :=
  let a := dist p x
  let b := dist p y
  let c := dist x y
  if 0 < κ then
    let r := Real.sqrt κ
    Real.arccos ((Real.cos (r * c) - Real.cos (r * a) * Real.cos (r * b)) /
      (Real.sin (r * a) * Real.sin (r * b)))
  else if κ < 0 then
    let r := Real.sqrt (-κ)
    Real.arccos ((Real.cosh (r * a) * Real.cosh (r * b) - Real.cosh (r * c)) /
      (Real.sinh (r * a) * Real.sinh (r * b)))
  else
    Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))

/-- The hinge angle is the joint limit of model angles as both parameters
approach zero from within their segments. -/
def IsHingeAngle {X : Type*} [MetricSpace X] {p : X} (κ : ℝ)
    (g h : Segment p) (θ : ℝ) : Prop :=
  Tendsto (fun st : ℝ × ℝ => comparisonAngle κ p (g.point st.1) (h.point st.2))
    (nhdsWithin (0, 0) (Ioc 0 g.length ×ˢ Ioc 0 h.length)) (nhds θ)

/-- Each hinge has an angle and satisfies comparison on some initial segments. -/
def PointwiseHingeComparison (X : Type*) [MetricSpace X] (κ : ℝ) : Prop :=
  ∀ (p : X) (g h : Segment p), ∃ θ ε : ℝ,
    IsHingeAngle κ g h θ ∧ 0 < ε ∧ ε ≤ g.length ∧ ε ≤ h.length ∧
      ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioo 0 ε,
        ComparisonAngleDefined κ p (g.point s) (h.point t) ∧
          comparisonAngle κ p (g.point s) (h.point t) ≤ θ

/-- Every point has a neighborhood satisfying Alexandrov four-point comparison. -/
def LocallyCBB (X : Type*) [MetricSpace X] (κ : ℝ) : Prop :=
  ∀ q : X, ∃ r > 0,
    ∀ p ∈ Metric.ball q r, ∀ x ∈ Metric.ball q r, ∀ y ∈ Metric.ball q r,
      ∀ z ∈ Metric.ball q r,
        ComparisonAngleDefined κ p x y → ComparisonAngleDefined κ p y z →
        ComparisonAngleDefined κ p z x →
        comparisonAngle κ p x y + comparisonAngle κ p y z + comparisonAngle κ p z x ≤
          2 * Real.pi

theorem main :
    ∀ (X : Type*) [MetricSpace X] [LocallyCompactSpace X] (κ : ℝ),
      IsLengthMetric X → PointwiseHingeComparison X κ → LocallyCBB X κ := by
  sorry

end OMA.S_mo_511701
