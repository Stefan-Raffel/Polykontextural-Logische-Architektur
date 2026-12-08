import Reformulation.Proemial.RandtafelCarrierBruecke

/-!
# Proemial.RandtafelAblauf — eine Runde Erkennen → Spiegelung → Wollen → Akt → Update

STANDALONE, NICHT im Aggregat;  Target `Probes`.  AxiomGate unberührt.  Bau nach
`KorpusRev2/Spec_Instanz_Ablauf_in_der_Zeit_Runde_Erkennen_Spiegelung_Wollen_Akt_Update_U1_08_12_Mathematiker.md`
(Mathematiker, 08.12.2026 06:56;  Architekt 06:54 „Vorschlag angenommen. Schreibe Spec").  Grundlage:  Faden Rev12
Fassung 13 (`Faden_Rev12_System_Subjektivitaet_und_Proemialrelation_Fassung13_08_12_Mathematiker.md`, md5 88fb9a80),
„Verbund und Proemialrelation", letzter Satz;  Phasenbild `Buridan_Phasenbild_Stand_08_12b.md` (md5 f62057bb), K16,
Φ6.2, Φ6.3, Φ1.5, Q12.  Konsumiert `Randtafel` und `RandtafelCarrierBruecke` (Stand `c8ea99e`);  ändert nichts davon.

**Formalisiert wird der Ablauf um den Ort, nicht der Wille.**  Der Akt ist ein Parameter (der genommene Vorzug `v`),
keine Operation, die ihn bestimmt.  Kein Schritt Relator → Relatum, keine Hebung, kein Du als Relatum.

**Ertrag oder Benennung (§4).**  BENENNUNG mit Zählung:  endliche Abbildungen auf den 64 Randtafeln.  **Erste Wache:**
generisch;  Günther-eigen ist nichts davon.

**Marken.**
SETZUNG DES ARCHITEKTEN (E159, Fassung 11):  U1 und der Ablauf — *„Im Ablauf in der Zeit geht, was der Wille an einer
Kontextur verwirklicht hat, als Randbedingung in das folgende Erkennen ein."*  In `upd` ist das der Teil „der Wert `v`
an der Kontextur `p`, an der er im Wollen genommen wurde, UNGESPIEGELT".
SETZUNG (Mathematiker):  der andere Teil von `upd`, „alle anderen Kontexturen wie in θ_E" (U2:  das Du behält seinen
Vorzug;  U3:  die im Erkennen offene Kontextur bleibt offen).  Nach dem Phasenbild (K16 c) trägt nur U1 als Komponente,
U2/U3 sind Beispiel.  Eine Stelle bei Günther für die Rückrichtung Wollen → Erkennen ist nicht belegt.
ZUORDNUNG:  `verteilung 0` / `verteilung 2` an Erkennen / Wollen (Haus G_1 / G_3);  `spiegel` an die Projektion.
gerechnet:  R1–R9.

**Zählung:**  Fin wie im Modul `Randtafel` (Haus 1, 2, 3 ↔ 0, 1, 2).

**R7, Klärung (gemessen).**  Auf den 12 Randtafeln mit genau einer offenen Kontextur und ohne Verwerfung, je zwei
Akte (24 Paare):  `runde` nach D5 wörtlich hat **16** Bilder, Fasern ≤ 2 (`runde_bilder`, `runde_fasern`).  Die **12**
des Phasenbilds entstehen mit `rundeU3`, die U3 auch dort anwendet, wo die offene Kontextur des Wollens dieselbe ist
wie die des Erkennens (Du offen):  dann wird die gerade gesetzte Kontextur wieder geöffnet und der Akt fällt weg
(`rundeU3_bilder`).  Die zwei Zählungen unterscheiden sich genau in den vier Tafeln mit offenem Du.

**Choice.**  Die Kardinalsätze tragen `Classical.choice` über die `Fintype`-Instanzen (wie im Modul `Randtafel`);
`ort_in_jeder_runde` trägt es über `RandtafelCarrierBruecke.tau_invariant_konst` (Faser, im Träger).
-/

namespace Reformulation.Proemial.RandtafelAblauf

open Reformulation.Proemial.Randtafel
open Reformulation.Proemial.RandtafelCarrierBruecke (BahnT tauB tau_invariant_konst)

/-! ## Teil 1 — Definitionen (D1–D7) -/

/-- **D1.**  Genau eine offene Kontextur, nämlich `p`. -/
def OffenGenau (θ : Tafel) (p : Ctx) : Prop := θ p = none ∧ ∀ q, q ≠ p → θ q ≠ none

instance (θ : Tafel) (p : Ctx) : Decidable (OffenGenau θ p) := inferInstanceAs (Decidable (_ ∧ ∀ _, _))

/-- Die (erste) offene Kontextur einer Tafel;  für Tafeln mit genau einer offenen Kontextur ist es diese. -/
def offenIn (θ : Tafel) : Ctx := if θ es = none then es else if θ ich = none then ich else du

/-- **D2.**  Die Spiegelung:  Erkennen → Wollen (Fassung 9/10, F3). -/
def spiegel (θ : Tafel) : Tafel := smulT ω θ

/-- **D4.**  Das Wollen nach dem Akt `v` an `p`. -/
def vollzogen (θW : Tafel) (p : Ctx) (v : Fin 3) : Tafel := Function.update θW p (some v)

/-- **D5.**  Das Update:  der Wert `v` an `p`, ungespiegelt (U1, SETZUNG DES ARCHITEKTEN);  alle anderen Kontexturen wie
in `θE` (U2, U3, SETZUNG des Mathematikers). -/
def upd (θE : Tafel) (p : Ctx) (v : Fin 3) : Tafel := Function.update θE p (some v)

/-- **D6.**  Eine Runde:  `upd` an der offenen Kontextur des gespiegelten Erkennens. -/
def runde (θE : Tafel) (v : Fin 3) : Tafel := upd θE (offenIn (spiegel θE)) v

/-- **D7.**  Erreichbar vom Erkennen aus, unter jeder Runde mit zulässigem Akt (D3:  `Mem v p_M`, keine Verwerfung). -/
inductive Erreichbar : Tafel → Prop
  | start : Erreichbar (verteilung 0)
  | schritt {θ : Tafel} (v : Fin 3) : Erreichbar θ → Mem v (offenIn (spiegel θ)) → Erreichbar (runde θ v)

/-- Die „gemischte" Erkenntnis-Tafel (Es 1, Ich ⊥, Du 0), Fin. -/
def gemischt : Tafel := mk3 (some 1) none (some 0)

/-- Tafeln sind durch ihre drei Werte bestimmt. -/
theorem tafel_eq_iff (θ θ' : Tafel) : θ = θ' ↔ (θ es = θ' es ∧ θ ich = θ' ich ∧ θ du = θ' du) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    funext p
    rcases ctx_cases p with rfl | rfl | rfl <;> assumption

/-! ## Teil 2 — R1–R3:  die Runden aus dem Erkennen und aus „gemischt" -/

/-- **R1.**  Die Spiegelung führt das Erkennen ins Wollen;  dessen einzige offene Kontextur ist das Es.  [Φ1] -/
theorem r1 : spiegel (verteilung 0) = verteilung 2 ∧ OffenGenau (verteilung 2) es ∧ offenIn (verteilung 2) = es := by
  refine ⟨omega_verteilung.1, ?_, ?_⟩ <;> decide

/-- **R2.**  Aus dem Erkennen:  Akt 0 führt zurück, Akt 1 nach „gemischt".  [K16] -/
theorem r2 : runde (verteilung 0) 0 = verteilung 0 ∧ runde (verteilung 0) 1 = gemischt := by
  constructor <;> rw [tafel_eq_iff] <;> decide

/-- Das Wollen nach dem Akt als Vorzug gelesen (an einer totalen Tafel). -/
def alsVorzug (θ : Tafel) (p : Ctx) : Fin 3 := (θ p).getD 0

/-- **R3.**  Aus „gemischt":  die Spiegelung ist (Es ⊥, Ich 1, Du 2);  Akt 0 macht das Wollen zum KREIS und führt
zurück ins Erkennen, Akt 1 macht es zur Hierarchie mit 1 oben und bleibt bei „gemischt".  Aus dem Erkennen sind beide
vollzogenen Wollen Hierarchien mit 2 oben.  [K16, Q12]  Fin. -/
theorem r3 :
    spiegel gemischt = mk3 none (some 1) (some 2) ∧
    (IsVorzug (alsVorzug (vollzogen (spiegel gemischt) es 0)) ∧ Kreis (alsVorzug (vollzogen (spiegel gemischt) es 0))) ∧
    runde gemischt 0 = verteilung 0 ∧
    (IsVorzug (alsVorzug (vollzogen (spiegel gemischt) es 1)) ∧ IsTop (alsVorzug (vollzogen (spiegel gemischt) es 1)) 1) ∧
    runde gemischt 1 = gemischt ∧
    (∀ v : Fin 3, Mem v es → IsVorzug (alsVorzug (vollzogen (spiegel (verteilung 0)) es v)) ∧
      IsTop (alsVorzug (vollzogen (spiegel (verteilung 0)) es v)) 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tafel_eq_iff]; decide
  · decide
  · rw [tafel_eq_iff]; decide
  · decide
  · rw [tafel_eq_iff]; decide
  · decide

/-! ## Teil 3 — R4, R6:  die erreichbaren Erkenntnis-Tafeln -/

theorem runde_auf_zwei : ∀ v : Fin 3, Mem v es →
    (runde (verteilung 0) v = verteilung 0 ∨ runde (verteilung 0) v = gemischt) ∧
    (runde gemischt v = verteilung 0 ∨ runde gemischt v = gemischt) := by
  intro v hv
  have hv' : v = 0 ∨ v = 1 := by revert v; decide
  rcases hv' with rfl | rfl
  · exact ⟨Or.inl r2.1, Or.inl r3.2.2.1⟩
  · exact ⟨Or.inr r2.2, Or.inr r3.2.2.2.2.1⟩

theorem offen_spiegel_erreicht : offenIn (spiegel (verteilung 0)) = es ∧ offenIn (spiegel gemischt) = es := by
  constructor
  · rw [r1.1]; exact r1.2.2
  · rw [r3.1]; decide

/-- **R4.**  Erreichbar sind genau das Erkennen und „gemischt";  in beiden ist das Du `some 0` (Haus 1) und das Ich
offen.  [K16 c, Punkt 2] -/
theorem r4 (θ : Tafel) : Erreichbar θ ↔ θ = verteilung 0 ∨ θ = gemischt := by
  constructor
  · intro h
    induction h with
    | start => exact Or.inl rfl
    | schritt v _ hv ih =>
      rcases ih with rfl | rfl
      · rw [offen_spiegel_erreicht.1] at hv; exact (runde_auf_zwei v hv).1
      · rw [offen_spiegel_erreicht.2] at hv; exact (runde_auf_zwei v hv).2
  · rintro (rfl | rfl)
    · exact Erreichbar.start
    · have h := Erreichbar.schritt 1 Erreichbar.start (by rw [offen_spiegel_erreicht.1]; decide)
      rwa [r2.2] at h

theorem r4_du_ich (θ : Tafel) (h : Erreichbar θ) : θ du = some 0 ∧ θ ich = none := by
  rcases (r4 θ).mp h with rfl | rfl <;> decide

/-- **R6.**  Gedächtnis eine Runde:  auf den erreichbaren Tafeln hängt die Runde nur vom Akt ab.  [K16 c, Punkt 4] -/
theorem r6 (θ θ' : Tafel) (h : Erreichbar θ) (h' : Erreichbar θ') (v : Fin 3) : runde θ v = runde θ' v := by
  rcases (r4 θ).mp h with rfl | rfl <;> rcases (r4 θ').mp h' with rfl | rfl <;> rw [tafel_eq_iff] <;>
    revert v <;> decide

/-! ## Teil 4 — R5, R9:  der Ort in jeder Runde -/

/-- **R5.**  In jeder erreichbaren Runde ist die offene Kontextur des Wollens das Es;  der Filter der Zulassung lässt
ihre Bahn ganz durch, und keine τ-invariante Auswertung trennt die zwei Akte.  [Φ6.3, L3] -/
theorem ort_in_jeder_runde (θ : Tafel) (h : Erreichbar θ) :
    offenIn (spiegel θ) = es ∧
    Filt (Zul (spiegel θ)) (Bahn es) = Bahn es ∧
    ∀ (β : Type) (F : BahnT es → β), (∀ x, F (tauB x) = F x) → ∀ x y, F x = F y := by
  have hoff : offenIn (spiegel θ) = es := by
    rcases (r4 θ).mp h with rfl | rfl
    · exact offen_spiegel_erreicht.1
    · exact offen_spiegel_erreicht.2
  have hnone : spiegel θ es = none := by
    rcases (r4 θ).mp h with rfl | rfl
    · rw [r1.1]; decide
    · rw [r3.1]; decide
  refine ⟨hoff, ?_, fun β F hF => tau_invariant_konst es F hF⟩
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    have hx' : ctxOf x = es := hx
    show spiegel θ (ctxOf x) ≠ some (third (ctxOf x))
    rw [hx', hnone]
    exact fun e => by cases e

/-- **R9.**  Wäre der Akt die Verwerfung, so wäre der Filter am Ort leer;  und die Verwerfung liegt nicht in der
Kontextur, D3 schließt sie also aus.  [Φ3.4, L7] -/
theorem r9 (θ : Tafel) (p : Ctx) :
    Filt (Zul (vollzogen (spiegel θ) p (third p))) (Bahn p) = ∅ ∧ ¬ Mem (third p) p := by
  refine ⟨(filt_bahn_leer _ p).mpr ?_, ?_⟩
  · simp [vollzogen]
  · rw [mem_iff_ne_third]; exact fun h => h rfl

/-! ## Teil 5 — R7:  nicht injektiv, mit Klärung der Zahl -/

-- Die Kardinalsätze über Tafeln und Paare brauchen eine tiefere Rekursion im `decide`.
set_option maxRecDepth 100000

/-- Der Bereich von R7:  genau eine offene Kontextur, und keine Verwerfung an den anderen. -/
def Bereich (θ : Tafel) : Prop := (∃ p, OffenGenau θ p) ∧ ∀ p, θ p ≠ none → Annahme θ p

instance (θ : Tafel) : Decidable (Bereich θ) := inferInstanceAs (Decidable (_ ∧ ∀ _, _))

/-- Die Runde mit U3 auch an der Kontextur, die im Erkennen offen war:  sie wird nach dem Update wieder geöffnet. -/
def rundeU3 (θE : Tafel) (v : Fin 3) : Tafel := Function.update (runde θE v) (offenIn θE) none

theorem card_bereich : Fintype.card {θ : Tafel // Bereich θ} = 12 := by decide

theorem card_paare : Fintype.card {q : Tafel × Fin 3 // Bereich q.1 ∧ Mem q.2 (offenIn (spiegel q.1))} = 24 := by
  decide

/-- **R7 (D5 wörtlich).**  16 Bilder. -/
theorem runde_bilder :
    Fintype.card {θ' : Tafel // ∃ θ : Tafel, ∃ v : Fin 3, Bereich θ ∧ Mem v (offenIn (spiegel θ)) ∧ runde θ v = θ'} = 16 := by
  decide

/-- **R7.**  Jede Faser hat höchstens zwei Paare;  die Runde ist nicht injektiv. -/
theorem runde_fasern : ∀ θ' : Tafel,
    Fintype.card {q : Tafel × Fin 3 // Bereich q.1 ∧ Mem q.2 (offenIn (spiegel q.1)) ∧ runde q.1 q.2 = θ'} ≤ 2 := by
  decide

/-- **R7, die Zahl des Phasenbilds.**  Mit U3 auch an der im Erkennen offenen Kontextur:  12 Bilder. -/
theorem rundeU3_bilder :
    Fintype.card {θ' : Tafel // ∃ θ : Tafel, ∃ v : Fin 3, Bereich θ ∧ Mem v (offenIn (spiegel θ)) ∧ rundeU3 θ v = θ'} = 12 := by
  decide

/-- **R7, wo die zwei Zählungen auseinandergehen:**  `runde` und `rundeU3` stimmen auf dem Bereich genau dann überein,
wenn die offene Kontextur des Erkennens nicht das Du ist. -/
theorem runde_gleich_rundeU3_iff : ∀ θ : Tafel, Bereich θ → ∀ v : Fin 3, Mem v (offenIn (spiegel θ)) →
    (runde θ v = rundeU3 θ v ↔ offenIn θ ≠ du) := by
  rw [forall_fun]
  intro a b c hB v hv
  rw [tafel_eq_iff]
  revert v hB hv
  revert a b c
  decide

/-! ## Teil 6 — R8:  die Gegenprobe „zurückspiegeln" -/

/-- Zurückspiegeln:  das vollzogene Wollen mit ω zurück, dann die im Erkennen offene Kontextur wieder öffnen. -/
def zurueck (θE : Tafel) (v : Fin 3) : Tafel :=
  Function.update (spiegel (vollzogen (spiegel θE) (offenIn (spiegel θE)) v)) (offenIn θE) none

/-- **R8.**  Aus dem Erkennen landet das Zurückspiegeln für beide Akte wieder im Erkennen:  der Akt wäre vergessen.
Darum ungespiegelt (U1).  [K16 a] -/
theorem r8 : ∀ v : Fin 3, Mem v es → zurueck (verteilung 0) v = verteilung 0 := by
  intro v hv
  have hv' : v = 0 ∨ v = 1 := by revert v; decide
  rcases hv' with rfl | rfl <;> rw [tafel_eq_iff] <;> decide

/-- **R8, Gegenstück.**  Die Runde (ungespiegelt) behält den Akt 1:  sie führt nach „gemischt", das Zurückspiegeln nicht. -/
theorem r8_unterschied : runde (verteilung 0) 1 ≠ zurueck (verteilung 0) 1 := by
  rw [r2.2, r8 1 (by decide)]
  intro h
  have := congrFun h es
  exact absurd this (by decide)

/-! ## Wachen (gemessen mit `#print axioms`, verbatim eingefroren) -/

/-- info: 'Reformulation.Proemial.RandtafelAblauf.tafel_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tafel_eq_iff

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r1

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r2

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r3

/-- info: 'Reformulation.Proemial.RandtafelAblauf.runde_auf_zwei' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runde_auf_zwei

/-- info: 'Reformulation.Proemial.RandtafelAblauf.offen_spiegel_erreicht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms offen_spiegel_erreicht

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r4

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r4_du_ich' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r4_du_ich

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r6

/-- info: 'Reformulation.Proemial.RandtafelAblauf.ort_in_jeder_runde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ort_in_jeder_runde

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r9

/-- info: 'Reformulation.Proemial.RandtafelAblauf.card_bereich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_bereich

/-- info: 'Reformulation.Proemial.RandtafelAblauf.card_paare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms card_paare

/-- info: 'Reformulation.Proemial.RandtafelAblauf.runde_bilder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runde_bilder

/-- info: 'Reformulation.Proemial.RandtafelAblauf.runde_fasern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms runde_fasern

/-- info: 'Reformulation.Proemial.RandtafelAblauf.rundeU3_bilder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rundeU3_bilder

/-- info: 'Reformulation.Proemial.RandtafelAblauf.runde_gleich_rundeU3_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runde_gleich_rundeU3_iff

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r8

/-- info: 'Reformulation.Proemial.RandtafelAblauf.r8_unterschied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms r8_unterschied

end Reformulation.Proemial.RandtafelAblauf
