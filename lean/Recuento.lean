import Trayectorias

/-!
# La forma reducida cuenta las marcas que efectivamente se emitieron
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso Proyecciones

def masa {M : Type} (u : M → ℕ) : Option M → ℕ
  | none => 0
  | some m => u m

def peso_lista {M : Type} (u : M → ℕ) (l : List M) := (l.map u).sum
def peso_grupo {M : Type} (u : M → ℕ) (l : Grupo M) := peso_lista u l.val

def Cuenta {A M : Type} (p : Aux A M) (u : M → ℕ) :=
  ∀ x n, Sale p x n → u x.2=n

variable {A B C M N L I : Type} {p : Aux A M} {q : A → Aux B N}
  {u : M → ℕ} {v : N → ℕ} {w : L → ℕ} {μ : Ultrafilter A}

theorem peso_saltar (u : M → ℕ) (m : Option M) (l : List M) :
    peso_lista u (saltar m l) = masa u m + peso_lista u l := by
  cases m <;> simp [peso_lista,masa,saltar]

theorem peso_empaquetar (u : M → ℕ) (l : List M) :
    masa (peso_grupo u) (empaquetar l) = peso_lista u l := by
  cases l <;> rfl

theorem Cuenta.elegir {f : I → Aux A M} (h : ∀ i, Cuenta (f i) u) :
    Cuenta (elige I f) u := by
  intro m n t
  cases t with
  | elige j q => exact h j _ _ q

theorem Cuenta.pedir {F : Filter I} {f : I → Aux A M} (h : ∀ i, Cuenta (f i) u) :
    Cuenta (consulta F f) u := by
  intro m n t
  cases t with
  | consulta j q => exact h j _ _ q

theorem Cuenta.blanco (μ : Ultrafilter A) {m : M} (e : u m=0) : Cuenta (Aux.blanco μ m) u := by
  apply Cuenta.pedir
  intro v x n t
  cases t;exact e

theorem Cuenta.consigna {f : M → N} (h : Cuenta p u) (g : ∀ m, v (f m)=u m) :
    Cuenta (Aux.consigna p f) v := by
  intro x n t
  obtain ⟨y,i,j,k,e,rfl⟩ := Sale.ligar t
  cases e
  exact (g _).trans (h _ _ k)

theorem Cuenta.unir {f : A → B → C} {g : M → N → L} (h : Cuenta p u) (k : ∀ a, Cuenta (q a) v)
    (e : ∀ m n, w (g m n)=u m+v n) : Cuenta (Aux.unir p q f g) w := by
  intro x n t
  obtain ⟨y,i,j,r,z,rfl⟩ := Sale.ligar t
  obtain ⟨b,l,t,g,s,rfl⟩ := Sale.ligar z
  cases s
  simpa only [Nat.add_zero,h _ _ r,k _ _ _ g] using e y.2 b.2

theorem Cuenta.inicio (U : Ultrafilter ℕ) : Cuenta (Aux.inicio U) (masa (fun _ => 1)) := by
  apply Cuenta.pedir
  intro i
  apply Cuenta.elegir
  intro b x n s
  cases b
  · cases s;rfl
  cases s with
  | marca e => cases e;rfl

variable {p : Aux A (Option M)}

theorem Cuenta.cruda (h : Cuenta p (masa u)) (μ : Ultrafilter A) (l : List Bool) :
    Cuenta (Aux.cruda μ p l) (fun m => peso_lista u (reducir m)) := by
  induction l with
  | nil =>
    intro x n s;cases s;rfl
  | cons b l ih =>
    cases b
    · rw [Aux.cruda]
      exact Cuenta.unir (Cuenta.blanco _ (u:=fun _ => 0) rfl)
        (fun _ => ih) (fun _ _ => (Nat.zero_add _).symm)
    rw [Aux.cruda]
    refine Cuenta.unir h (fun _ => ih) ?_
    intro m t
    cases m <;> simp [peso_lista,masa,reducir]

theorem Cuenta.natural (h : Cuenta p (masa u)) (U : Ultrafilter ℕ) (μ : Ultrafilter A) :
    Cuenta (Aux.natural U μ p) (masa (peso_grupo u)) :=
  Cuenta.elegir (fun _ => Cuenta.pedir (fun _ => (h.cruda μ _).consigna
    (fun _ => peso_empaquetar _ _)))

variable {Q : Type} {T : Arbol Q A} {n : ℕ}

theorem Cuenta.cadena (h : Cuenta p (masa u)) (C : Cierre T B) (r : Ord) (x : Estado T μ n) :
    Cuenta (Aux.cadena C p r x) (peso_lista u) := by
  classical
  induction r using WellFoundedLT.induction generalizing x with
  | ind r ih =>
    rw [Aux.cadena]
    split
    · exact Cuenta.blanco _ rfl
    split
    · exact Cuenta.elegir fun s => Cuenta.pedir fun _ =>
        Cuenta.unir h (fun _ => ih _ (saldo_menor s) _) (peso_saltar _)
    exact Cuenta.elegir fun i => i.elim

theorem Cuenta.grande (h : Cuenta p (masa u)) (C : Cierre T B) (r : Ord) (x : Estado T μ n) :
    Cuenta (Aux.grande C p r x) (masa (peso_grupo u)) :=
  (h.cadena C r x).consigna (peso_empaquetar u)

end Particion592.Interaccion
#print axioms Particion592.Interaccion.Cuenta.natural
#print axioms Particion592.Interaccion.Cuenta.grande
