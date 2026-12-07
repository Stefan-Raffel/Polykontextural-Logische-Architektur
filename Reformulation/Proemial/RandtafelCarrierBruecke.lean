import Reformulation.Proemial.Randtafel
import Reformulation.Proemial.ProemialCarrier

/-!
# Proemial.RandtafelCarrierBruecke — der Ort der offenen Kontextur als Faser über `figNe`

STANDALONE, NICHT im Aggregat;  Target `Probes`.  AxiomGate unberührt.  Bau nach
`KorpusRev2/Spec_Instanz_Bruecke_B1_Randtafel_an_ProemialCarrier_figNe_Faser_07_12_Mathematiker.md`
(Mathematiker, 07.12.2026 18:31;  Architekt 18:29 „Baue die erste Brücke zum Träger der Proemialrelation").
Grundlage:  `Notiz_Was_am_Ort_geschieht_und_die_Verknuepfung_mit_dem_Aggregat_drei_Bruecken_07_12_Mathematiker.md`
(md5 3c229598), Brücke B1.  Konsumiert `Randtafel` (Stand `4076355`) und `ProemialCarrier`, über diese
`TwoPlaceOccupancy` und `Kenogram.OccupancySeparation`;  ändert nichts davon.

**Was die Brücke zeigt.**  Zwei Bestände, die bisher nichts voneinander wissen, sagen an einer Stelle dasselbe.
Die Plätze des Moduls `Randtafel` sind die Faser über Günthers zweistelliger Figur `figNe` mit drei Werten
(`platzFaser`, die Umkehrung von `TwoPlaceOccupancy.fiberDistinctEquiv`);  die zwei Plätze einer Kontextur sind
die Faser mit zwei Werten (`bahnFaser`).  τ wird dabei `swapOnFiber`, die Wertvertauschung wird `permAct`, die
Ordnung `A_<` wird die steigende Belegung.  `ort_ist_faser` (B7):  An der offenen Kontextur einer Verteilung lässt
der Filter die ganze Faser durch, und keine τ-invariante Auswertung trennt ihre zwei Punkte — die Aussage
`keine_aequivariante_auswahl` des Moduls `Randtafel` und `NoInvariantOrderFromFiber` des Trägers an einem Gegenstand.
`gegenstueck` (B8):  An den zwei anderen Kontexturen zeichnet die Verteilung genau einen Punkt aus.

**Ertrag oder Benennung (§4).**  BENENNUNG:  Transport längs Bijektionen zwischen endlichen Typen (Stufe
ZUSAMMENSTELLUNG, Brücke plus vorhandene Stücke).  Ertrag ist allein, dass zwei getrennt gebaute Bestände
dasselbe sagen.  **Kein §20-Anspruch, keine Ledger-Zeile** — wie im Kopf von `ProemialCarrier`.  Kein Feld zu
`Carrier`, keine Konjunktion „Carrier + Randtafel" (Grund 1 dort:  eine nullstellige Konjunktion fordert nichts an).
Kein Schritt Relator → Relatum;  A20-4 bleibt ohne Träger.

**Grund 4 im Kopf von `ProemialCarrier`, zitiert:**  *„Die Ordnungsseite ist importiert, und das Feld daneben sagt
es. `order_actualization` benutzt die Ordnung von `Fin 2`; `no_invariant_order_from_fiber` sagt, dass aus der Faser
allein kein Ordnungsdatum zu gewinnen ist. … Zusammen ergeben sie nicht zwei Aktualisierungen derselben Basis,
sondern eine aus der Basis und eine aus einem fremden Datum."*
**Lesart dazu (ZUORDNUNG, Faden Rev12 Fassung 9, md5 cccf49ab, „Das Potential"):**  Die Randtafel ist der Ort, aus
dem das importierte Ordnungsdatum kommt (`gegenstueck`:  an den nicht offenen Kontexturen liegt es in der Tafel, als
Lesung);  an der offenen Kontextur kommt keins (`ort_ist_faser`).  **„Der Ort, an dem der Wille eintritt, ist die
Faser über `figNe`" ist ZUORDNUNG, nicht Satz;**  `ort_ist_faser` beweist die drei Teilaussagen, nicht die Lesung.
Erkennen und Wollen sind nicht gebaut (wie im Kopf von `ProemialCarrier`);  die Verteilungen heißen `verteilung w`.

**KONVENTION in `gegenstueck`:  der Vorzug steht an erster Stelle** — der ausgezeichnete Punkt der Kontextur `p`
unter `verteilung w` ist der Platz, dessen erster Wert `w` ist.  Fassung 9 lässt beide Lesungen des Vorzugs zu;
`umkehrRand` tauscht die Auszeichnung (`gegenstueck_umkehr`).

**Choice (gemessen, Wachen am Dateiende).**  Jeder Satz, der die Faser `DistinctFiber` nennt, trägt
`[propext, Classical.choice, Quot.sound]` — in der Sache, nicht in der Taktik:  schon der Träger zahlt
(`swapOnFiber`, `permAct`, `fiberDistinctEquiv` sind im Bestand mit diesem Profil gewacht;  die Faser ist über
`Kenogram.canonicalize` definiert).  Das gilt auch für `platzFaser_val`, dessen Beweis `rfl` ist.  Die Sätze ohne
Faser (`idx_*`, `einb_*`, `mem_of_bahn`, `lt_iff_idx_lt`, `verteilung_*`, `mem_lo_or_hi`, `gegenstueck_offen`,
`gegenstueck_umkehr`) sind `[propext]`.

Kein `sorry`, kein `axiom`, kein `native_decide`.
-/

namespace Reformulation.Proemial.RandtafelCarrierBruecke

open Reformulation.Proemial.Randtafel
open Reformulation.Proemial.TwoPlaceOccupancy
open Reformulation.Proemial.ProemialCarrier (upActual downActual)
open Reformulation.Kenogram.OccupancySeparation (RisingOccupancy upPair downPair)

/-! ## Teil 1 — Plätze als Faser über `figNe` mit drei Werten (D1;  B1, B2) -/

/-- **D1.**  Ein Platz ist eine Zweierbelegung mit verschiedenen Werten:  die Umkehrung von
`TwoPlaceOccupancy.fiberDistinctEquiv` bei drei Werten (wiederverwendet;  `Platz` ist dessen Bildtyp). -/
def platzFaser : Platz ≃ DistinctFiber 3 := fiberDistinctEquiv.symm

theorem platzFaser_val (x : Platz) : (platzFaser x).1 = ![x.1.1, x.1.2] := rfl

/-- **B1.**  τ ist der Faser-Tausch. -/
theorem platzFaser_tau (x : Platz) : platzFaser (tau x) = swapOnFiber (platzFaser x) := by
  apply Subtype.ext
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- **B2.**  Die Wertvertauschung auf den Plätzen ist `permAct`. -/
theorem platzFaser_smul (σ : Equiv.Perm (Fin 3)) (x : Platz) :
    platzFaser (smulP σ x) = permAct σ (platzFaser x) := by
  apply Subtype.ext
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-! ## Teil 2 — die Bahn einer Kontextur als Faser mit zwei Werten (D2, D3;  B3–B5) -/

/-- **D2.**  Die Bahn von `p` als Typ:  die zwei Plätze von `p`. -/
abbrev BahnT (p : Ctx) := {x : Platz // ctxOf x = p}

/-- Die Umbenennung der Werte von `p` auf `Fin 2`:  `p.1.1 ↦ 0`, sonst `1`. -/
def idx (p : Ctx) (v : Fin 3) : Fin 2 := if v = p.1.1 then 0 else 1

/-- Die Einbettung `Fin 2 → Fin 3` auf die Werte von `p`:  `0 ↦ p.1.1`, `1 ↦ p.1.2`. -/
def einb (p : Ctx) (i : Fin 2) : Fin 3 := if i = 0 then p.1.1 else p.1.2

theorem idx_ne : ∀ (p : Ctx) (a b : Fin 3), Mem a p → Mem b p → a ≠ b → idx p a ≠ idx p b := by decide
theorem einb_ne : ∀ (p : Ctx) (i j : Fin 2), i ≠ j → einb p i ≠ einb p j := by decide
theorem einb_mem : ∀ (p : Ctx) (i : Fin 2), Mem (einb p i) p := by decide
theorem einb_idx : ∀ (p : Ctx) (v : Fin 3), Mem v p → einb p (idx p v) = v := by decide
theorem idx_einb : ∀ (p : Ctx) (i : Fin 2), idx p (einb p i) = i := by decide

theorem mem_of_bahn {p : Ctx} (x : BahnT p) : Mem x.1.1.1 p ∧ Mem x.1.1.2 p := by
  have h := mem_ctxOf x.1
  rw [x.2] at h
  exact h

/-- Ein Faserpunkt mit zwei Werten ist durch seine zwei Werte bestimmt. -/
theorem fib_eq_iff (f g : DistinctFiber 2) : f = g ↔ f.1 0 = g.1 0 ∧ f.1 1 = g.1 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    apply Subtype.ext
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1

theorem fib_ne (f : DistinctFiber 2) : f.1 0 ≠ f.1 1 :=
  (canonicalize_eq_figNe_iff_pointwise f.1).mp f.2

/-- **D3.**  Die zwei Plätze von `p` sind die Faser über `figNe` mit zwei Werten;  die Werte von `p` der Größe
nach auf `Fin 2`. -/
def bahnFaser (p : Ctx) : BahnT p ≃ DistinctFiber 2 where
  toFun x := ⟨![idx p x.1.1.1, idx p x.1.1.2], by
    rw [canonicalize_eq_figNe_iff_pointwise]
    exact idx_ne p _ _ (mem_of_bahn x).1 (mem_of_bahn x).2 x.1.2⟩
  invFun f := ⟨⟨(einb p (f.1 0), einb p (f.1 1)), einb_ne p _ _ (fib_ne f)⟩, by
    rw [ctxOf_eq_iff]
    exact ⟨einb_mem p _, einb_mem p _⟩⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    show (einb p (idx p x.1.1.1), einb p (idx p x.1.1.2)) = x.1.1
    rw [einb_idx p _ (mem_of_bahn x).1, einb_idx p _ (mem_of_bahn x).2]
  right_inv f := by
    rw [fib_eq_iff]
    exact ⟨idx_einb p _, idx_einb p _⟩

theorem bahnFaser_val (p : Ctx) (x : BahnT p) :
    (bahnFaser p x).1 0 = idx p x.1.1.1 ∧ (bahnFaser p x).1 1 = idx p x.1.1.2 := ⟨rfl, rfl⟩

/-- τ auf der Bahn. -/
def tauB {p : Ctx} (x : BahnT p) : BahnT p := ⟨tau x.1, (ctxOf_tau x.1).trans x.2⟩

/-- **B3.**  Auf der Bahn ist τ der Faser-Tausch. -/
theorem bahnFaser_tau (p : Ctx) (x : BahnT p) : bahnFaser p (tauB x) = swapOnFiber (bahnFaser p x) := by
  rw [fib_eq_iff]
  exact ⟨rfl, rfl⟩

/-- Der Platz `(p.1.1, p.1.2)` als Punkt der Bahn. -/
def platzAuf (p : Ctx) : BahnT p := ⟨⟨(p.1.1, p.1.2), ne_of_lt p.2⟩, ctxOf_pair p⟩

theorem idx_lo : ∀ p : Ctx, idx p p.1.1 = 0 := by decide
theorem idx_hi : ∀ p : Ctx, idx p p.1.2 = 1 := by decide

/-- **B4.**  Der Platz `(p.1.1, p.1.2)` geht auf `upActual`, der Platz `(p.1.2, p.1.1)` auf `downActual`. -/
theorem bahnFaser_up_down (p : Ctx) :
    bahnFaser p (platzAuf p) = upActual ∧ bahnFaser p (tauB (platzAuf p)) = downActual := by
  refine ⟨?_, ?_⟩ <;> rw [fib_eq_iff]
  · exact ⟨idx_lo p, idx_hi p⟩
  · exact ⟨idx_hi p, idx_lo p⟩

theorem lt_iff_idx_lt : ∀ (p : Ctx) (a b : Fin 3), Mem a p → Mem b p → a ≠ b → (a < b ↔ idx p a < idx p b) := by
  decide

/-- **B5.**  Die Ordnung `A_<` des Moduls `Randtafel` (L4) ist die steigende Belegung des Trägers
(`order_actualization`). -/
theorem aless_rising (p : Ctx) (x : BahnT p) : Aless x.1 ↔ RisingOccupancy (bahnFaser p x).1 :=
  lt_iff_idx_lt p _ _ (mem_of_bahn x).1 (mem_of_bahn x).2 x.1.2

/-! ## Teil 3 — keine τ-invariante Auswertung trennt die zwei Punkte (B6) -/

/-- Hilfssatz:  zwei Punkte der Faser mit zwei Werten sind gleich oder vertauscht. -/
theorem fib_zwei (f g : DistinctFiber 2) : g = f ∨ g = swapOnFiber f := by
  have key : ∀ a b c d : Fin 2, a ≠ b → c ≠ d → (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by decide
  rcases key _ _ _ _ (fib_ne f) (fib_ne g) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; rw [fib_eq_iff]; exact ⟨h0, h1⟩
  · right; rw [fib_eq_iff]; exact ⟨h0, h1⟩

/-- Hilfssatz (Spec B6):  auf der Faser mit zwei Werten ist der Faser-Tausch die Wertvertauschung `swap 0 1`. -/
theorem swapOnFiber_eq_permAct (f : DistinctFiber 2) : swapOnFiber f = permAct (Equiv.swap 0 1) f := by
  have key : ∀ a b : Fin 2, a ≠ b → Equiv.swap 0 1 a = b ∧ Equiv.swap 0 1 b = a := by decide
  obtain ⟨h0, h1⟩ := key _ _ (fib_ne f)
  rw [fib_eq_iff]
  exact ⟨h0.symm, h1.symm⟩

/-- **B6.**  Jede τ-invariante Auswertung auf der Bahn einer Kontextur ist konstant.  Beweis über `bahnFaser` und
`TwoPlaceOccupancy.invariant_const_two`:  der Brückensatz zwischen `Randtafel.keine_aequivariante_auswahl` (L3) und
`ProemialCarrier.NoInvariantOrderFromFiber`. -/
theorem tau_invariant_konst {β : Type*} (p : Ctx) (F : BahnT p → β) (hF : ∀ x, F (tauB x) = F x) :
    ∀ x y, F x = F y := by
  let G : DistinctFiber 2 → β := fun f => F ((bahnFaser p).symm f)
  have hG : ∀ (π : Equiv.Perm (Fin 2)) (f : DistinctFiber 2), G (permAct π f) = G f := by
    intro π f
    rcases fib_zwei f (permAct π f) with h | h
    · rw [h]
    · rw [h]
      show F ((bahnFaser p).symm (swapOnFiber f)) = F ((bahnFaser p).symm f)
      have e : (bahnFaser p).symm (swapOnFiber f) = tauB ((bahnFaser p).symm f) := by
        apply (bahnFaser p).injective
        rw [Equiv.apply_symm_apply, bahnFaser_tau, Equiv.apply_symm_apply]
      rw [e, hF]
  intro x y
  have := invariant_const_two G hG (bahnFaser p x) (bahnFaser p y)
  simpa [G] using this

/-! ## Teil 4 — der Ort:  die offene Kontextur der Verteilung (B7) -/

theorem verteilung_offen : ∀ w : Fin 3, verteilung w (offen w) = none := by decide

/-- **B7.**  Für jede Verteilung `w`:  (a) der Filter ihrer Zulassung lässt die Bahn der offenen Kontextur ganz
durch;  (b) `bahnFaser (offen w)` bildet diese Bahn bijektiv auf die ganze Faser über `figNe` ab;  (c) keine
τ-invariante Auswertung trennt ihre zwei Punkte.  ZUORDNUNG (nicht Satz):  das ist der Ort, an dem der Wille
eintritt. -/
theorem ort_ist_faser (w : Fin 3) :
    Filt (Zul (verteilung w)) (Bahn (offen w)) = Bahn (offen w) ∧
    Function.Bijective (bahnFaser (offen w)) ∧
    ∀ (β : Type) (F : BahnT (offen w) → β), (∀ x, F (tauB x) = F x) → ∀ x y, F x = F y := by
  refine ⟨?_, (bahnFaser (offen w)).bijective, fun β F hF => tau_invariant_konst (offen w) F hF⟩
  ext x
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have h' : ctxOf x = offen w := h
    show verteilung w (ctxOf x) ≠ some (third (ctxOf x))
    rw [h', verteilung_offen]
    exact fun e => by cases e

/-! ## Teil 5 — das Gegenstück:  die zwei geordneten Kontexturen (B8) -/

theorem verteilung_nicht_offen : ∀ (w : Fin 3) (p : Ctx), p ≠ offen w → verteilung w p = some w ∧ Mem w p := by
  decide

theorem mem_lo_or_hi : ∀ (p : Ctx) (v : Fin 3), Mem v p → v = p.1.1 ∨ v = p.1.2 := by decide

theorem up_iff (p : Ctx) (x : BahnT p) : bahnFaser p x = upActual ↔ x.1.1.1 = p.1.1 := by
  have key : ∀ (p : Ctx) (a b : Fin 3), Mem a p → Mem b p → a ≠ b →
      ((idx p a = 0 ∧ idx p b = 1) ↔ a = p.1.1) := by decide
  rw [fib_eq_iff]
  exact key p _ _ (mem_of_bahn x).1 (mem_of_bahn x).2 x.1.2

theorem down_iff (p : Ctx) (x : BahnT p) : bahnFaser p x = downActual ↔ x.1.1.1 = p.1.2 := by
  have key : ∀ (p : Ctx) (a b : Fin 3), Mem a p → Mem b p → a ≠ b →
      ((idx p a = 1 ∧ idx p b = 0) ↔ a = p.1.2) := by decide
  rw [fib_eq_iff]
  exact key p _ _ (mem_of_bahn x).1 (mem_of_bahn x).2 x.1.2

/-- **B8.**  An jeder nicht offenen Kontextur `p` gibt die Verteilung `w` den Wert `w`, und `w ∈ p`;  genau der
Platz der Bahn, dessen erster Wert `w` ist, ist ausgezeichnet, und unter `bahnFaser` ist er `upActual`, wenn
`w = p.1.1`, und `downActual`, wenn `w = p.1.2`.  KONVENTION:  der Vorzug steht an erster Stelle (Fassung 9 lässt
beide Lesungen zu).  Lesart (ZUORDNUNG):  dort liegt das Ordnungsdatum in der Randtafel, als Lesung — das „fremde
Datum" aus Grund 4 im Kopf von `ProemialCarrier`. -/
theorem gegenstueck (w : Fin 3) (p : Ctx) (hp : p ≠ offen w) :
    verteilung w p = some w ∧ Mem w p ∧
    (∀ x : BahnT p, x.1.1.1 = w ↔ bahnFaser p x = (if w = p.1.1 then upActual else downActual)) ∧
    (∃ x : BahnT p, x.1.1.1 = w ∧ ∀ y : BahnT p, y.1.1.1 = w → y = x) := by
  obtain ⟨hv, hm⟩ := verteilung_nicht_offen w p hp
  have hiff : ∀ x : BahnT p, x.1.1.1 = w ↔ bahnFaser p x = (if w = p.1.1 then upActual else downActual) := by
    intro x
    by_cases h : w = p.1.1
    · rw [if_pos h, up_iff, h]
    · rw [if_neg h, down_iff]
      rcases mem_lo_or_hi p w hm with h' | h'
      · exact absurd h' h
      · rw [h']
  refine ⟨hv, hm, hiff, ?_⟩
  refine ⟨(bahnFaser p).symm (if w = p.1.1 then upActual else downActual), ?_, ?_⟩
  · rw [hiff, Equiv.apply_symm_apply]
  · intro y hy
    apply (bahnFaser p).injective
    rw [Equiv.apply_symm_apply, ← hiff]
    exact hy

/-- **B8, an der offenen Kontextur:**  dort gibt die Verteilung keinen Wert, und `w` liegt nicht in ihr. -/
theorem gegenstueck_offen : ∀ w : Fin 3, verteilung w (offen w) = none ∧ ¬ Mem w (offen w) := by decide

/-- **B8, Zusatz (Umkehr).**  Unter `umkehrRand` trägt die nicht offene Kontextur `p` den anderen Wert, und der
ausgezeichnete Punkt geht in den anderen Punkt der Bahn über:  `x` ist für `w` ausgezeichnet genau dann, wenn
`τ x` für den anderen Wert ausgezeichnet ist. -/
theorem gegenstueck_umkehr (w : Fin 3) (p : Ctx) (hp : p ≠ offen w) :
    umkehrRand (verteilung w) p = some (other p w) ∧
    ∀ x : BahnT p, x.1.1.1 = w ↔ (tauB x).1.1.1 = other p w := by
  have h1 : ∀ (w : Fin 3) (p : Ctx), p ≠ offen w → umkehrRand (verteilung w) p = some (other p w) := by
    decide
  have key : ∀ (p : Ctx) (a b w : Fin 3), Mem a p → Mem b p → a ≠ b → Mem w p → (a = w ↔ b = other p w) := by
    decide
  refine ⟨h1 w p hp, fun x => ?_⟩
  exact key p _ _ w (mem_of_bahn x).1 (mem_of_bahn x).2 x.1.2 (verteilung_nicht_offen w p hp).2

/-! ## Wachen (gemessen mit `#print axioms`, verbatim eingefroren) -/

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.platzFaser_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms platzFaser_val

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.platzFaser_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms platzFaser_tau

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.platzFaser_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms platzFaser_smul

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.idx_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms idx_ne

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.einb_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms einb_ne

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.einb_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms einb_mem

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.einb_idx' depends on axioms: [propext] -/
#guard_msgs in #print axioms einb_idx

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.idx_einb' depends on axioms: [propext] -/
#guard_msgs in #print axioms idx_einb

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.mem_of_bahn' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_of_bahn

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.fib_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fib_eq_iff

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.fib_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fib_ne

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.bahnFaser_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms bahnFaser_val

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.bahnFaser_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms bahnFaser_tau

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.idx_lo' depends on axioms: [propext] -/
#guard_msgs in #print axioms idx_lo

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.idx_hi' depends on axioms: [propext] -/
#guard_msgs in #print axioms idx_hi

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.bahnFaser_up_down' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms bahnFaser_up_down

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.lt_iff_idx_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms lt_iff_idx_lt

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.aless_rising' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aless_rising

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.fib_zwei' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fib_zwei

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.swapOnFiber_eq_permAct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms swapOnFiber_eq_permAct

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.tau_invariant_konst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms tau_invariant_konst

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.verteilung_offen' depends on axioms: [propext] -/
#guard_msgs in #print axioms verteilung_offen

/--
info: 'Reformulation.Proemial.RandtafelCarrierBruecke.ort_ist_faser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ort_ist_faser

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.verteilung_nicht_offen' depends on axioms: [propext] -/
#guard_msgs in #print axioms verteilung_nicht_offen

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.mem_lo_or_hi' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_lo_or_hi

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.up_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms up_iff

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.down_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms down_iff

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.gegenstueck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gegenstueck

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.gegenstueck_offen' depends on axioms: [propext] -/
#guard_msgs in #print axioms gegenstueck_offen

/-- info: 'Reformulation.Proemial.RandtafelCarrierBruecke.gegenstueck_umkehr' depends on axioms: [propext] -/
#guard_msgs in #print axioms gegenstueck_umkehr

end Reformulation.Proemial.RandtafelCarrierBruecke
