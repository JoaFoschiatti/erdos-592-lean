import Centro

/-!
# Repetición y paso por un hijo único

Se usan las mismas posiciones físicas y la misma ley de referencia.
En el modo de paso se selecciona un solo hijo. En el modo de repetición
se puede pedir toda longitud positiva.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion.Espina
open Proceso Tuplas

variable {A M G : Type} {U : Ultrafilter ℕ} {μ : Ultrafilter A} {u : M → ℕ}
  {p : Aux A (List M)} {D : G → Adorno (List M)} {F : G → Rama A}
  {P : Adorno (List M)} {x : Rama A} {S T : Banda}

def multi (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Aux A (List M)) :
    Aux (List A) (List M) :=
  Aux.consigna (Aux.natural U μ (Aux.consigna p some)) (List.flatten ∘ desplegar)

def mono (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Aux A (List M)) :
    Aux (List A) (List M) :=
  consulta (serie U 2) fun t =>
    Aux.consigna (Aux.cruda μ (Aux.consigna p some) (distribuir t)) (List.flatten ∘ reducir)

def pasa (U : Ultrafilter ℕ) (μ : Ultrafilter A) (x : Rama A) : Rama (List A) :=
  ⟨ordinaria U μ [x],x.zona⟩

def unicoFisico (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Proceso A) :=
  consulta (serie U 2) fun t => fila μ p (distribuir t)

theorem borrar_multi (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Aux A (List M)) :
    Aux.olvida (multi U μ p)=abrir U μ (Aux.olvida p) := by
  rw [multi,Aux.olvida_consigna,Aux.olvida_natural,Aux.olvida_consigna]

theorem borrar_mono (U : Ultrafilter ℕ) (μ : Ultrafilter A) (p : Aux A (List M)) :
    Aux.olvida (mono U μ p)=unicoFisico U μ (Aux.olvida p) := by
  simp only [mono,Aux.olvida_consulta,Aux.olvida_consigna,Aux.olvida_cruda,unicoFisico]

theorem peso_flat (u : M → ℕ) (l : List (List M)) :
    peso_lista u l.flatten = peso_lista (peso_lista u) l := by
  induction l with
  | nil => rfl
  | cons m l ih => rw [List.flatten_cons,peso_append,ih,peso_cons]

theorem cuenta_multi (U : Ultrafilter ℕ) (μ : Ultrafilter A)
    (h : Cuenta p (peso_lista u)) : Cuenta (multi U μ p) (peso_lista u) := by
  apply Cuenta.consigna ((h.consigna (f:=some) (v:=masa (peso_lista u)) (fun _ => rfl)).natural _ _)
  intro v
  cases v with
  | none => rfl
  | some t => exact peso_flat _ _

theorem cuenta_mono (U : Ultrafilter ℕ) (μ : Ultrafilter A)
    (h : Cuenta p (peso_lista u)) : Cuenta (mono U μ p) (peso_lista u) :=
  Cuenta.pedir fun _ =>
    ((h.consigna (f:=some) (v:=masa (peso_lista u)) (fun _ => rfl)).cruda _ _).consigna
      fun _ => peso_flat _ _

theorem traduce_con (e : (Aux.olvida p).transmite μ) (h : ∀ g, Proyecta p (D g) (F g).juego)
    (k : ∀ g, Pocos (D g)) : Traduce μ (Aux.consigna p some) D F where
  transmite := by rw [Aux.olvida_consigna];exact e
  vacia := by
    intro W E K w t
    obtain ⟨_,_,_,_,⟨a,_⟩,_⟩ := eval_alguno (Interpreta.consigna t)
    contradiction
  etiqueta := by
    intro g W E K w t
    apply h g
    refine Interpreta.mono (Interpreta.consigna t) ?_
    rintro _ _ ⟨_,a,d⟩
    cases a
    exact d
  finita := k

theorem mascara_unica {p : Aux A (List M)} (μ : Ultrafilter A) (l : List Bool) :
    (Aux.cruda μ (Aux.consigna p some) l).cumple
      (fun v => ∀ z ∈ v.2, z≠none) := by
  induction l with
  | nil => exact fun _ e => False.elim (List.not_mem_nil e)
  | cons b l ih =>
    cases b
    · rw [Aux.cruda,Aux.unir,cumple_ligar,Aux.blanco,cumple]
      exact Eventually.of_forall fun _ => (cumple_ligar _ _ _).mpr ih
    rw [Aux.cruda,Aux.unir,cumple_ligar,Aux.consigna,cumple_ligar]
    apply cumple_siempre
    intro a
    rw [cumple,cumple_ligar]
    exact cumple_mono (fun _ g => List.forall_mem_cons.mpr ⟨Option.some_ne_none _,g⟩) ih

theorem paso_unico (lib : U.toFilter ≤ atTop) (e : (Aux.olvida p).transmite μ)
    (d : Pocos P) (q : Proyecta p P x.juego) :
    Proyecta (mono U μ p) P (pasa U μ x).juego := by
  let D := fun _ : Unit => P
  let F := fun _ : Unit => x
  have t := traduce_con (D:=D) (F:=F) e (fun _ => q) (fun _ => d)
  intro W E K w h
  rw [mono,eval] at h
  rw [pasa,ordinaria,eval]
  refine (h.and_eventually (orden_fila lib 1)).mono ?_
  rintro l ⟨m,j,k,rfl,len,ord⟩
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
  rw [montar_eq]
  rw [distribuir_eq] at m
  apply t.a_fila (t:=[()]) (b:=[true]) ord rfl rfl
  refine eval_mono ?_ (eval_test (mascara_unica _ _)
    (eval_test (cuenta_cruda _ _ _) (Interpreta.consigna m)))
  rintro ⟨v,s⟩ _ t ⟨sel,z,l,r,g⟩
  have eq : s.length=1 := z.trans (cuenta_plazas ord)
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp eq
  cases y with
  | none => exact (sel _ List.mem_cons_self rfl).elim
  | some y =>
    have a : P (y++[]) l := r
    rw [List.append_nil] at a
    exact ⟨l,⟨rfl,l,a,[],⟨rfl,rfl⟩,(List.append_nil _).symm⟩,g⟩

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.paso_unico
