import Reformulation.Proemial.RandtafelSprung

/-!
# Proemial.RandtafelStationen — die Runde als drei Schritte:  Übergang T, Akt am offenen Es, Ich öffnen

STANDALONE, NICHT im Aggregat;  Target `Probes`.  AxiomGate unberührt.  Bau nach
`KorpusRev2/Spec_Instanz_Runde_als_drei_Schritte_Uebergang_T_Akt_am_offenen_Es_Ich_oeffnen_Modul_RandtafelStationen_14_12_Mathematiker.md`
(Mathematiker, 14.12.2026 16:23;  Architekt 16:21 „ja, schreibe").
Grundlage:  Sonde 21 der Instanz (Notiz md5 2248bef5, §§ 4, 7, 8;  Probe `Sonde21_Es_offen_Probe_Impl.lean`, md5 5317da3b).
Konsumiert `RandtafelSprung` (und damit `Randtafel`, `RandtafelAblauf`) am Stand `3dcb227`;  ändert nichts davon.

**Formalisiert wird der Ort des Akts, nicht der Wille.**  Der Akt ist ein Parameter (der Wert `v`), wie im Ablauf.

**Zählung:**  Fin.  Es {0,1}, Ich {1,2}, Du {0,2};  ω = Tausch 0 ↔ 2.

**Was gebaut ist.**  `runde θ v` legt den Akt an die Kontextur, die im Spiegelbild offen ist (`offenIn (spiegel θ)`).  Für
jede Tafel mit offenem Ich ist das dasselbe wie drei Schritte (`runde_als_drei_schritte`):  der Übergang `ueberstellung` (offenes
Ich → offenes Es, das Du bleibt), der Akt v an das offene Es (`aktAmEs`), das Öffnen des Ich (`oeffneIch`).  Die zwei
Zwischenstationen sind benannt:  nach `ueberstellung` ist genau das Es offen (`ueberstellung_hin`), nach dem Akt ist nichts offen
(`nach_akt_nichts_offen`).  Der Bestand greift auf die mittlere Station nur über `offenIn (spiegel θ)` zu;  hier steht sie
als Station.

**Marken.**
* `ueberstellung`, `aktAmEs`, `oeffneIch`, `platzteil` sind Definitionen, KEINE Setzung.
* Der Name „Überstellung" (des Eintrags vom Es an das Ich) ist bestimmt vom Architekten (14.12.2026, nach dem Vorschlag
  von Horistês HO-283);  im Bezeichner ohne Umlaut, `ueberstellung`.  Der Arbeitsname der Spezifikation war mit „wenden"
  (Wendefolgen, seit 05.12.) besetzt und ist ersetzt.  `ueberstellung` ist `spiegel` mit
  stehendem Eintrag des Du (`ueberstellung_sonst_spiegel`, `ueberstellung_hin`);  es ist NICHT die Spiegelung
  (E182:  „Spiegelung" nur für (0 2)).  `spiegel` selbst lässt den Eintrag des Du nicht (`spiegel_laesst_du_nicht`).
* Dass die mittlere Station „das Wollen" ist, ist LESART des Mathematikers (Aufnahme Sonde 21) unter der ZUORDNUNG der
  Namen im Bestand;  dass das Es der Tafel die Bilder sind, ist LESART des Architekten vom 14.12. 16:15.  Keins von beiden
  steht in einem Satz.

**Erste Wache.**  Das Zerlegen einer Abbildung in drei ist generische Mathematik;  Günther-eigen ist daran nichts.
Formalisiert wird der Ort des Akts, nicht der Wille.  T besteht nach Sonde 21 MA5, MA11 und MA6 (b) und fällt an MA4 und
(D*) (Modellanforderungen Fassung 3, md5 dd9f57e2);  das Modul löst den Posten VORG NICHT.
Nach Horistês HO-277 (14.12.2026 16:32;
`KorpusRev2/Antwort_Horistes_Uebergang_T_MA4_MA6_Dstern_Datum_G_MA3_gegen_1962_Name_14_12.md`, md5 f11064a2) gehört T
weder zur Wahl (er hat keine Alternative;  gewählt wird erst der Akt v am offenen Es) noch zum Wechsel;  er ist der Gang
zwischen zwei Haltungen in einer Runde.  Dass er an MA4 und (D*) fällt, sagt:  dieser Gang ist nicht der proemiale
Wechsel.  Nach HO-279 ist die Bindung, mit der T MA6 (b) besteht, die eines Transports — erst lesen, dann den gelesenen
Platz leeren (T = „Es öffnen" nach „Ich := ω (Es-Eintrag)");  sie ist einseitig und hielte auch mit fremden Alphabeten.

**Ertrag oder Benennung (§4 CLAUDE.md).**  BENENNUNG.  Benannt werden ein Übergang und zwei Stationen;  der Hauptsatz
`runde_als_drei_schritte` ist eine Gleichung zwischen Definitionen auf 9 Tafeln × 3 Werten, entschieden.  Kein Ergebnis
des Bestands ändert sich.

**Nicht gebaut (Spec § 3, „nicht verlangt").**  Die Einzigkeit von T unter den 3 888 parameterfreien Übergängen (nur in
Python, Sonde 21 F4);  eine Entsprechung bei vier Werten;  Aussagen über `rundeB`, den Sprung, `Oben`.

**Axiomprofile (gemessen, Wachen am Dateiende).**  Kein `Classical.choice`.  Die Aussagen über alle Tafeln laufen über die
Entscheidungsinstanzen des Moduls `Randtafel` (`decForallFunOpt`, `decForallCtx`).  Die Gleichungen stehen punktweise
(`∀ q : Ctx`), wie in der Probe;  eine innere Allaussage über `Ctx` zog in Sonde 20 Choice (r2b), hier nicht verwendet
außer als äußerer Quantor.

Kein `sorry`, kein `axiom`, kein `native_decide`, kein `: True`-Feld.
-/

namespace Reformulation.Proemial.RandtafelStationen

open Reformulation.Proemial.Randtafel Reformulation.Proemial.RandtafelAblauf Reformulation.Proemial.RandtafelSprung

/-! ## Definitionen -/

/-- Der Übergang T, die Überstellung (Name:  Architekt, 14.12.2026):  Es und Ich tauschen mit ω, das Du bleibt.  `spiegel` mit stehendem
Eintrag des Du. -/
def ueberstellung (θ : Tafel) : Tafel := Function.update (spiegel θ) du (θ du)

/-- Der Akt v am Es. -/
def aktAmEs (θ : Tafel) (v : Fin 3) : Tafel := upd θ es v

/-- Das Ich öffnen (im Bestand inline in `rundeB`, `rundeBoben`). -/
def oeffneIch (θ : Tafel) : Tafel := Function.update θ ich none

/-- Der Platzteil (Sonde 18):  das Ich erhält den Eintrag des Es, das Es wird offen. -/
def platzteil (θ : Tafel) : Tafel := Function.update (Function.update θ ich (θ es)) es none

/-! ## Der Übergang `ueberstellung` (s6 der Sonde, in fünf Teilen) -/

/-- **Hin.**  `ueberstellung` führt offenes Ich in offenes Es und lässt den Eintrag des Du. -/
theorem ueberstellung_hin : ∀ θ : Tafel, OffenGenau θ ich → OffenGenau (ueberstellung θ) es ∧ ueberstellung θ du = θ du := by decide

/-- **Zurück.**  `ueberstellung` führt offenes Es in offenes Ich und lässt den Eintrag des Du. -/
theorem ueberstellung_zurueck : ∀ θ : Tafel, OffenGenau θ es → OffenGenau (ueberstellung θ) ich ∧ ueberstellung θ du = θ du := by decide

/-- **Involutiv.** -/
theorem ueberstellung_involutiv : ∀ (θ : Tafel) (q : Ctx), ueberstellung (ueberstellung θ) q = θ q := by decide

/-- **Keine Verwerfung.**  Aus einer Tafel mit offenem Ich ohne Verwerfung macht `ueberstellung` keine mit Verwerfung. -/
theorem ueberstellung_ohne_verwerfung :
    ∀ θ : Tafel, OffenGenau θ ich → (∀ p, ¬ Verwerfung θ p) → ∀ p, ¬ Verwerfung (ueberstellung θ) p := by decide

/-- **`spiegel` lässt den Eintrag des Du nicht:**  an `verteilung 0` wird 0 zu 2. -/
theorem spiegel_laesst_du_nicht : spiegel (verteilung 0) du ≠ verteilung 0 du := by decide

/-- Außerhalb des Du ist `ueberstellung` die Spiegelung. -/
theorem ueberstellung_sonst_spiegel : ∀ (θ : Tafel) (q : Ctx), q ≠ du → ueberstellung θ q = spiegel θ q := by decide

/-! ## Die Runde als drei Schritte (s8 der Sonde) -/

/-- **Zweite Station.**  Nach dem Akt am offenen Es ist nichts offen. -/
theorem nach_akt_nichts_offen :
    ∀ (θ : Tafel) (v : Fin 3) (p : Ctx), OffenGenau θ ich → aktAmEs (ueberstellung θ) v p ≠ none := by decide

/-- **Hauptsatz.**  Für jede Tafel mit offenem Ich:  erst `ueberstellung`, dann der Akt v an das offene Es, dann das Ich öffnen —
das ist `runde θ v`. -/
theorem runde_als_drei_schritte :
    ∀ (θ : Tafel) (v : Fin 3) (q : Ctx), OffenGenau θ ich → oeffneIch (aktAmEs (ueberstellung θ) v) q = runde θ v q := by
  decide

/-! ## Wahlweise (Spec § 3):  `runde` an der diktierenden Kontextur;  der Platzteil (s3, s3b, s7 der Sonde) -/

/-- Bei offenem Es ist jedes e ein Widerstand. -/
theorem es_offen_widerstand : ∀ (θ : Tafel) (e : Fin 3), OffenGenau θ es → Widerstand θ e := by decide

/-- Bei offenem Es ist `rundeV1` die Runde B oben. -/
theorem es_offen_rundeV1 :
    ∀ (θ : Tafel) (e v u : Fin 3) (q : Ctx), OffenGenau θ es → rundeV1 θ e v u q = rundeBoben θ e u q := by decide

/-- Bei offenem Es schreibt `runde` an das Ich (die diktierende Kontextur) … -/
theorem es_offen_runde_schreibt_ich :
    ∀ (θ : Tafel) (v : Fin 3) (q : Ctx), OffenGenau θ es → runde θ v q = upd θ ich v q := by decide

/-- … und lässt das Es offen. -/
theorem es_offen_runde_bleibt : ∀ (θ : Tafel) (v : Fin 3), OffenGenau θ es → OffenGenau (runde θ v) es := by decide

/-- Bei offenem Ich schreibt `runde` an das Es (die diktierende Kontextur). -/
theorem ich_offen_runde_schreibt_es :
    ∀ (θ : Tafel) (v : Fin 3) (q : Ctx), OffenGenau θ ich → runde θ v q = upd θ es v q := by decide

/-- Der Platzteil macht aus `verteilung 0` die Tafel (⊥, 0, 0) mit Verwerfung am Ich. -/
theorem platzteil_verteilung_null : platzteil (verteilung 0) es = none ∧ platzteil (verteilung 0) ich = some 0 ∧
    platzteil (verteilung 0) du = some 0 ∧ Verwerfung (platzteil (verteilung 0)) ich := by decide

/-! ## Wachen — gemessene Axiomprofile, verbatim eingefroren (Stand des Baus 14.12.2026) -/

/-- info: 'Reformulation.Proemial.RandtafelStationen.ueberstellung_hin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ueberstellung_hin

/-- info: 'Reformulation.Proemial.RandtafelStationen.ueberstellung_zurueck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ueberstellung_zurueck

/-- info: 'Reformulation.Proemial.RandtafelStationen.ueberstellung_involutiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ueberstellung_involutiv

/-- info: 'Reformulation.Proemial.RandtafelStationen.ueberstellung_ohne_verwerfung' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ueberstellung_ohne_verwerfung

/-- info: 'Reformulation.Proemial.RandtafelStationen.spiegel_laesst_du_nicht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spiegel_laesst_du_nicht

/-- info: 'Reformulation.Proemial.RandtafelStationen.ueberstellung_sonst_spiegel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ueberstellung_sonst_spiegel

/-- info: 'Reformulation.Proemial.RandtafelStationen.nach_akt_nichts_offen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nach_akt_nichts_offen

/-- info: 'Reformulation.Proemial.RandtafelStationen.runde_als_drei_schritte' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runde_als_drei_schritte

/-- info: 'Reformulation.Proemial.RandtafelStationen.es_offen_widerstand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms es_offen_widerstand

/-- info: 'Reformulation.Proemial.RandtafelStationen.es_offen_rundeV1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms es_offen_rundeV1

/-- info: 'Reformulation.Proemial.RandtafelStationen.es_offen_runde_schreibt_ich' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms es_offen_runde_schreibt_ich

/-- info: 'Reformulation.Proemial.RandtafelStationen.es_offen_runde_bleibt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms es_offen_runde_bleibt

/-- info: 'Reformulation.Proemial.RandtafelStationen.ich_offen_runde_schreibt_es' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ich_offen_runde_schreibt_es

/-- info: 'Reformulation.Proemial.RandtafelStationen.platzteil_verteilung_null' depends on axioms: [propext] -/
#guard_msgs in #print axioms platzteil_verteilung_null

end Reformulation.Proemial.RandtafelStationen
