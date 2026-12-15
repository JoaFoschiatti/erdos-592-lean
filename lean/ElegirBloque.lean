import ReunirOrdenes

/-!
# Una consulta al comienzo de la suma

El rango se establece sobre el exponente de la potencia de ω. La
primera respuesta decide en qué sumando se realizará el resto de
la etapa y con ello la relación de orden entre las alternativas.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion.Espina
open Proceso Rangos

variable {A : Base} {M : Type} {B : ℕ → Base} {I : ℕ → Type}
  {V : Votos I} {u : M → ℕ} {d a : Ord} {n : ℕ} {S : Banda}
  {e : (Σ n, I n) → Ord} {z : (j : Σ n, I n) → (B j.1).P M}

def unirAux (V : Votos I) (B : ℕ → Base) (z : (j : Σ n, I n) → (B j.1).P M) :
    (reunir B).P M :=
  consulta V.J (fun j => (z j).ligar (fun x => da (inclusion B j.1 x.1,x.2)))

def unirRama (V : Votos I) (B : ℕ → Base) (S : Banda) (z : (j : Σ n, I n) → (B j.1).R) :
    (reunir B).R :=
  ⟨consulta V.J (fun j => (z j).juego.ligar (da ∘ inclusion B j.1)),S⟩

theorem olvida_suma (V : Votos I) (B : ℕ → Base) (z : (j : Σ n, I n) → (B j.1).P M) :
    Aux.olvida (unirAux V B z) = consulta V.J
      (fun j => (Aux.olvida (z j)).ligar (da ∘ inclusion B j.1)) := by
  change (consulta _ _ : Aux (Valores B) (List M)).ligar _ = _
  simp only [ligar,Aux.olvida,dos_ligar,Function.comp_def]

theorem aporta_suma (h : Sube V d e) (a1 : 0<a)
    (g : ∀ j, (B j.1).alto (a*ω^(e j)) (z j)) :
    (reunir B).alto (a*ω^d) (unirAux V B z) := by
  intro X r T D W b k grande m
  have pos : 0 < b+a*ω^d := (mul_pos a1 (opow_pos _ omega0_pos)).trans_le le_add_self
  refine ⟨fun e => (pos.ne' e).elim,Tramos.por_dentro
    (m.dividir (fun _ _ f => .inl f)) ?_⟩
  intro c lt N P t y
  have alto := V.desde ((eventually_gt_atTop N).filter_mono Modelos.libre)
  have ancho : ∀ᶠ i in Modelos.semillas, ∀ᶠ v in (B i).U, inclusion B i v ∈ W := grande
  rw [olvida_suma,ligar] at y
  obtain ⟨j,r1,⟨low,hi⟩,big,ok⟩ :=
    ((t.pide y).and ((h a b c a1 lt).and (alto.and (V.desde ancho)))).exists
  refine ⟨_,big,_,low,hi,_,r1,?_⟩
  rw [dos_ligar]
  have grado := g j
  unfold Base.alto at grado
  apply grado.usa (V:={v | inclusion B j.1 v ∈ W}) (D:=D ∘ inclusion B j.1) ok
  refine ⟨?_,?_,fun _ v => m.vale _ v⟩
  · intro v hv x hx
    exact ⟨_,hv,rfl,hx⟩
  intro v hv w hw l
  exact m.orden _ hv _ hw (.inr ⟨_,v,w,rfl,rfl,l⟩)

theorem cuenta_suma (V : Votos I) (g : ∀ j, Cuenta (z j) (peso_lista u)) :
    Cuenta (unirAux V B z) (peso_lista u) := by
  apply Cuenta.pedir
  intro j x n h
  obtain ⟨v,i,k,q,w,rfl⟩ := Sale.ligar h
  cases w
  exact g j _ _ q

theorem tramite (V : Votos I) {f : (j : Σ n, I n) → Proceso (B j.1).V}
    (h : ∀ j, (f j).transmite (B j.1).U) :
    (consulta V.J (fun j => (f j).ligar (da ∘ inclusion B j.1))).transmite (lotes B) := by
  intro P m
  have ancho : ∀ᶠ i in Modelos.semillas, ∀ᶠ v in (B i).U, P (inclusion B i v) := m
  rw [cumple]
  filter_upwards [V.desde ancho] with j q
  rw [cumple_ligar]
  exact h j _ q

theorem normal_suma (V : Votos I) (g : ∀ j, Normal (B j.1) u (z j)) :
    Normal (reunir B) u (unirAux V B z) :=
  ⟨cuenta_suma V (fun j => (g j).cuenta),
    by rw [olvida_suma];exact tramite V (fun j => (g j).transmite)⟩

variable {f : (j : Σ n, I n) → (B j.1).R}

theorem valida_suma (V : Votos I) (h : ∀ j, (f j).zona=S)
    (g : ∀ j, (f j).valida (B j.1).U) :
    (unirRama V B S f).valida (reunir B).U := by
  refine ⟨fun j => ?_,tramite (f:=fun j => (f j).juego) V (fun j => (g j).2)⟩
  exact senales_ligar (senales_mono (g j).1 (h j).le) (fun _ => trivial)

theorem proyecta_suma (V : Votos I) {P : Adorno (List M)}
    (h : ∀ j, Proyecta (z j) P (f j).juego) :
    Proyecta (unirAux V B z) P (unirRama V B S f).juego := by
  intro W E K w q
  change ∃ᶠ j in V.J, ((f j).juego.ligar (da ∘ inclusion B j.1)).eval E K w
  rw [unirAux,eval] at q
  refine q.mono fun j hj => ?_
  rw [eval_ligar] at hj ⊢
  simp only [eval,Function.comp_apply,List.append_nil] at hj ⊢
  exact h j E _ _ hj

def eleccion {activo : Bool} (V : Votos I) (B : ℕ → Base)
    (e : (Σ n, I n) → Ord) (h : Sube V d e)
    (R : (j : Σ n, I n) → Operador A (B j.1) u (e j) activo) :
    Operador A (reunir B) u d activo where
  produce p := unirAux V B (fun j => (R j).produce p)
  lee p s x := unirRama V B (alcance activo s x.zona) (fun j => (R j).lee p s x)
  normal g := normal_suma V (fun j => (R j).normal g)
  eleva a1 g := aporta_suma h a1 (fun j => (R j).eleva a1 g)
  zona _ _ _ := rfl
  valida g m _ := valida_suma V (fun j => (R j).zona _ _ _) (fun j => (R j).valida g m _)
  proy g z m := proyecta_suma V (fun j => (R j).proy g z m)

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.eleccion
