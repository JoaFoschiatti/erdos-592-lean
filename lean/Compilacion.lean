import PautaLista
import TiposFinitos

/-!
# Subir una capa de descripciones y elecciones

En los dos modelos físicos se utiliza el mismo lenguaje finito. La
realización de una operación épsilon puede depender del estado actual
a cada nueva repetición de una casilla.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Proyecciones Reflejo

variable {A Q B G M : Type} {μ : Ultrafilter A} {U : Ultrafilter ℕ} {T : Arbol Q A}
    {p : Aux A (Option M)} {c : Cierre T B} {D : G → Adorno M}
    {Z : G → Banda} {C : Compatible G} {F : G → Rama A}
    {n : ℕ} {r : Ord} {x : Estado T μ n}

def zonas (Z : G → Banda) (n : ℕ) (l : Pauta G n) := region Z l.val

def arreglo (U : Ultrafilter ℕ) (μ : Ultrafilter A) (F : G → Rama A)
    (Z : G → Banda) (l : Pauta G n) : Rama (List A) :=
  ⟨pedidos U μ F (permite l.val),region Z l.val⟩

structure Compila {G M B : Type} (μ : Ultrafilter B)
    (p : Aux B (Option (Grupo M))) (D : G → Adorno M) (Z : G → Banda)
    (C : Compatible G) (n : ℕ) (F : Pauta G n → Rama B) : Prop extends
    Realiza μ p (lee_grupo D) (zonas Z n) (se_juntan Z C n) F where
  todo : ∀ l : Pauta G n, Proyecta p (Paquete (lee D l.val)) (F l).juego

theorem compila_de [Finite G] {ν : Ultrafilter B} {q : Aux B (Option (Grupo M))}
    {f : Pauta G n → Rama B}
    (t : (Aux.olvida q).transmite ν)
    (o : Proyecta q (Fijo none) (mudo ν)) (d : ∀ g, Pocos (D g))
    (z : ∀ l : Pauta G n, (f l).zona=region Z l.val)
    (v : ∀ l, (f l).valida ν)
    (j : ∀ {i a b} {l r : Pauta G n}, Juntas Z C i a b l.val r.val → Afin i a b ν (f l) (f r))
    (u : ∀ l : Pauta G n, Proyecta q (Paquete (lee D l.val)) (f l).juego) :
    Compila ν q D Z C n f where
  transmite := t
  vacia := o
  etiqueta l := Proyecta.restringir (u l) (fun _ _ h => en_grupo h)
  finita l s := pocas_lecturas d l.val s.val
  sitio := z
  buena := v
  junta := j
  todo := u

theorem Realiza.natural [Finite G] (z : Realiza μ p D Z C F)
    (lib : U.toFilter ≤ atTop) (n : ℕ) :
    Compila (padron U μ) (Aux.natural U μ p) D Z C n (arreglo U μ F Z) := by
  apply compila_de _ (z.toTraduce.omite_natural lib) z.finita (fun _ => rfl)
  · intro l
    exact ⟨fun t => senales_mono (ordinaria_zona U (z.todas _)) (z.acotada t.property),
      fun _ e t => ordinaria_transmite _ (z.todas _) _ e⟩
  · intro i a b l r h
    exact ordinarias_conjuntas (I:=↥(permite l.val)) (J:=↥(permite r.val))
      (L:=fun v => v.val.map F) (R:=fun v => v.val.map F) lib
      (fun v => ⟨z.todas _,z.acotada v.property⟩)
      (fun v => ⟨z.todas _,z.acotada v.property⟩)
      (fun u v => z.alinea h u.property v.property)
  · exact fun _ => z.toTraduce.naturales lib _
  rw [Aux.olvida_natural]
  exact transmite_abrir U z.transmite

theorem Realiza.lista [Finite G] (z : Realiza μ p D Z C F)
    (c : Cierre T B) (h : fondo x r) :
    Compila (terminado c x) (Aux.grande c p r x) D Z C n (en_lista c x F) := by
  apply compila_de _ (omite_grande c z.vacia h) z.finita
    (fun l => z.frente_zona c l.val) _ _ (z.toTraduce.lee_lista c h)
  · rw [Aux.olvida_grande]
    exact transmite_consumir _ _ _ z.transmite
  · intro l
    have v := z.frente_valido c l.val
    exact ⟨v.emite _,v.transmite x _ h.activo⟩
  intro i a b l t j
  exact (z.frente_junta c j).junta x _ _ h.activo

/-- El alfabeto terminal guarda el número de bloque y el evento.
La guía solo necesita una cota uniforme sobre esos números. -/
abbrev Letra (L : ℕ) := {s : Senal // s.tiempo<L}

instance (L : ℕ) : Finite (Letra L) := by
  let f : Letra L → Fin L × Prefijos.Evento := fun s => (⟨s.val.tiempo,s.property⟩,s.val.evento)
  apply Finite.of_injective f
  rintro ⟨⟨i,e⟩,_⟩ ⟨⟨j,g⟩,_⟩ eq
  simp only [f,Prod.mk.injEq,Fin.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  rfl

def da_letra {L : ℕ} (s : Letra L) : Adorno Unit := fun _ l => l=[s.val]
def region_letra {L : ℕ} (s : Letra L) : Banda := {s.val}
def par_letra (L : ℕ) : Compatible (Letra L) := fun i a b s t =>
  s=t ∧ s.val.evento.actor=i ∧ s.val.evento.finaliza=false ∧
    s.val.evento.cede a=true ∧ s.val.evento.cede b=true

def juego_letra {L : ℕ} (U : Ultrafilter ℕ) (s : Letra L) : Rama ℕ :=
  ⟨hoja U s.val,region_letra s⟩

theorem realiza_letra (L : ℕ) (U : Ultrafilter ℕ) :
    Realiza U (Aux.inicio U) da_letra region_letra (par_letra L) (juego_letra U) where
  transmite := by rw [Aux.olvida_inicio];exact transmite_semilla U
  vacia := Proyecta.omite_hoja _
  etiqueta _ := Proyecta.inicio U _
  finita _ _ := Finite.of_injective (fun _ => ()) (fun u v _ =>
    Subtype.ext (u.property.trans v.property.symm))
  sitio _ := rfl
  buena _ := ⟨hoja_senales _ _,hoja_transmite _ _⟩
  junta := by
    rintro _ _ _ _ _ ⟨rfl,a,b,c,d⟩
    exact hoja_compartida U a b c d

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Realiza.natural
#print axioms Particion592.Interaccion.Realiza.lista
#print axioms Particion592.Interaccion.realiza_letra
