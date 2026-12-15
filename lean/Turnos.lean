import Fase

/-!
# Las dos permutaciones posibles al final de una fase

La pareja activa alterna hasta su doble. En las otras dos parejas se
observan solo los movimientos de uno de los dos actores de la fase.
-/

namespace Particion592.Reflejo

inductive Hasta (d o : Actor) : Actor → Actor → Diario → Prop where
  | solo (h : Nat) : Hasta d o d o [(d,h)]
  | mas {a b : Actor} {s : Diario} (h : Nat) :
      Hasta d o b a s → Hasta d o a b ((a,h)::s)

def Empieza (x : Actor) (l : Diario) := ∃ h z, l=(x,h)::z

structure Distintos (a b c : Actor) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

variable {a b c d o : Actor} {z t l s : Diario} {p : Cota}
variable {u : Nat} {g : Bool}

theorem Distintos.ciclo (h : Distintos a b c) : Distintos b c a :=
  ⟨h.bc,h.ab.symm,h.ac.symm⟩

theorem Distintos.giro (h : Distintos a b c) : Distintos b a c :=
  ⟨h.ab.symm,h.bc,h.ac⟩

theorem Hasta.cabeza (h : Hasta d o a b z) : Empieza a z := by
  cases h <;> exact ⟨_,_,rfl⟩

theorem Hasta.ultimo (h : Hasta d o a b z) : ∃ k, (d,k) ∈ z := by
  induction h with
  | solo k => exact ⟨k,List.mem_cons_self⟩
  | mas _ _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k,List.mem_cons_of_mem _ hk⟩

theorem Hasta.orden (h : Hasta d o a b z) : (a=d ∧ b=o) ∨ (a=o ∧ b=d) := by
  induction h with
  | solo => exact .inl ⟨rfl,rfl⟩
  | mas _ _ ih => exact ih.elim (fun e => .inr e.symm) (fun e => .inl e.symm)

theorem Hasta.en_par (h : Hasta d o a b z) : ∀ x ∈ z, x.1=d ∨ x.1=o := by
  induction h with
  | solo k =>
    intro x hx
    rw [List.mem_singleton] at hx
    exact .inl (congrArg Prod.fst hx)
  | mas _ e ih =>
    rintro y hy
    rcases List.mem_cons.mp hy with rfl|t
    · exact e.orden.elim (fun r => .inr r.2) (fun r => .inl r.2)
    exact ih y t

theorem Hasta.inicia (h : Hasta d o a b z) (p : Cota) (t : Diario) :
    Empieza a (fisica p z ++ t) := by
  obtain ⟨k,v,rfl⟩ := h.cabeza
  exact ⟨_,_,rfl⟩

theorem Hasta.alternan (h : Hasta d o a b z) (ne : a≠b)
    (toma : Empieza o t) (ct : cambios t) : cambios (fisica p z ++ t) := by
  induction h with
  | solo k =>
    obtain ⟨v,s,rfl⟩ := toma
    exact ⟨ne,ct⟩
  | @mas a b z k h ih =>
    have g := ih ne.symm
    obtain ⟨v,s,eq⟩ := h.inicia p t
    change cambios ((a,min 3 (min (p a) k))::(fisica p z ++ t))
    rw [eq] at g ⊢
    exact ⟨ne,g⟩

theorem Hasta.lectura (h : Hasta d o a b z) (p : Cota) :
    observar a b (fisica p z) = fisica p z := by
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  apply decide_eq_true
  change u.1=a ∨ u.1=b
  rcases h.orden with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.en_par u hu
  exact (h.en_par u hu).symm

theorem observar_cambia (x y : Actor) (l : Diario) : observar x y l = observar y x l := by
  unfold observar
  apply List.filter_congr
  intro a _
  simp [or_comm]

theorem observar_unir (x y : Actor) (l t : Diario) :
    observar x y (l++t) = observar x y l ++ observar x y t := by
  simp [observar]

theorem Hasta.omitir (h : Hasta d o a b z) (f : Distintos d o c) (p : Cota)
    (x : Actor) :
    observar x c (fisica p z) = voz x (fisica p z) := by
  unfold observar voz
  apply List.filter_congr
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have nc : v.1 ≠ c := by
    rcases h.en_par v hv with l|l
    · exact fun e => f.ac (l.symm.trans e)
    exact fun e => f.bc (l.symm.trans e)
  apply Bool.eq_iff_iff.mpr
  simp [pone,nc]
  exact ⟨fun e => decide_eq_true e,fun e => of_decide_eq_true e⟩

theorem Hasta.actuo (h : Hasta d o a b z) (p : Cota) :
    voz d (fisica p z) ≠ [] := by
  obtain ⟨j,e⟩ := h.ultimo
  have mem : pone p (d,j) ∈ voz d (fisica p z) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,e,rfl⟩,by simp [pone]⟩
  intro eq
  rw [eq] at mem
  contradiction

theorem Hasta.recibe_inicio (h : Hasta d o a b z) (e : recibe g u (z++t)) :
    recibe g u z := by
  obtain ⟨k,v,rfl⟩ := h.cabeza
  exact e

theorem Rango.juntar (hz : Rango z) (ht : Rango t) : Rango (z++t) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hz a) (ht a)

end Particion592.Reflejo
#print axioms Particion592.Reflejo.Hasta.alternan
