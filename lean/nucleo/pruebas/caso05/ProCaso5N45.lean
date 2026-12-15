import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg45extra : Nat := tomaNumero% "datos/P5-45.extra"
noncomputable def pg45M : Mundo := presenta baseL 45 pg45extra

private noncomputable def pg45G : Grupo := tomaGrupo% "datos/P5-45.serie"
private theorem pg45Gf0 : pg45G.t.bien pg45M.n pg45M.w := by decide +kernel
private theorem pg45Gf1 : buscar pg45M pg45G.b pg45G.mascara pg45G.t.a pg45G.d.a pg45G.a := by decide +kernel
private theorem pg45Gf2 : buscar pg45M pg45G.b pg45G.mascara pg45G.t.b pg45G.d.b pg45G.l := by decide +kernel
private theorem pg45Gf3 : buscar pg45M pg45G.b pg45G.mascara pg45G.t.c pg45G.d.c pg45G.c := by decide +kernel
private theorem pg45Gf4 : enlaza pg45M pg45G.t pg45G.d 1 pg45G.u := by decide +kernel
private theorem pg45Gf5 : enlaza pg45M pg45G.t pg45G.d 2 pg45G.v := by decide +kernel
private theorem pg45Gf6 : enlaza pg45M pg45G.t pg45G.d 3 pg45G.w := by decide +kernel
private theorem reglaspg45G : Reglas pg45M pg45G :=
  ⟨pg45Gf0,pg45Gf1,pg45Gf2,pg45Gf3,pg45Gf4,pg45Gf5,pg45Gf6⟩

private noncomputable def pg45F : Placa := tomaPlaca% "datos/P5-45.placa"
private theorem pg45Ff0 : pg45F.normal := by decide +kernel
private theorem pg45Ff1 : sinLetras pg45F.n pg45F.nodos := by decide +kernel
private theorem pg45Ff2 : pg45F.giros := by decide +kernel
private theorem pg45Ff3 : seguidas pg45F.m pg45F.nodos pg45F.cola pg45F.reforzar := by decide +kernel
private theorem pg45Ff4 : presenteEn pg45F.n pg45F.nodos pg45F.pago pg45F.acierto := by decide +kernel
private theorem pg45Ff5 : presenteEn pg45F.n pg45F.nodos pg45F.falta pg45F.fallo := by decide +kernel
private theorem pg45Ff6 : buscar pg45M pg45G.b pg45G.mascara pg45F.idiomas pg45F.destinos pg45F.busqueda := by decide +kernel
private theorem pg45Ff7 : saltos pg45M pg45F.n pg45F.nodos pg45F.falta pg45F.idiomas pg45F.destinos := by decide +kernel
private theorem pg45Ff8 : bordes pg45M.n pg45F.n pg45G.t pg45F.nodos pg45F.pago pg45F.cola := by decide +kernel
private theorem pg45Ff9 : pg45F.publica := by decide +kernel
private theorem listapg45F : Lista pg45M pg45G pg45F :=
  ⟨pg45Ff0,pg45Ff1,pg45Ff2,pg45Ff3,pg45Ff4,pg45Ff5,pg45Ff6,pg45Ff7,pg45Ff8,pg45Ff9⟩

private noncomputable def pg45T : TablaProducto := tomaProducto% "datos/P5-45.prod"
private theorem pg45Tf0 : pg45M.w=28 := by decide +kernel
private theorem pg45Tf1 : acaba pg45M.n pg45T.t := by decide +kernel
private theorem pg45Tf2 : registro pg45M.m pg45T.inicio.cant pg45T.t pg45T.inicio.datos := by decide +kernel
private theorem pg45Tf3 : indica pg45M.m pg45T.lista pg45T.inicio.control := by decide +kernel
private theorem pg45Tf4 : carga pg45M.m pg45T.lista pg45T.t pg45T.v pg45T.completar := by decide +kernel
private theorem pg45Tf5 : buscar pg45M pg45T.b pg45T.mascara pg45T.t.a pg45T.d.x pg45T.da := by decide +kernel
private theorem pg45Tf6 : buscar pg45M pg45T.b pg45T.mascara pg45T.t.b pg45T.d.y pg45T.db := by decide +kernel
private theorem pg45Tf7 : enLetra pg45M pg45T.t pg45T.d 1 pg45T.uno := by decide +kernel
private theorem pg45Tf8 : enLetra pg45M pg45T.t pg45T.d 2 pg45T.dos := by decide +kernel
private theorem pg45Tf9 : enLetra pg45M pg45T.t pg45T.d 3 pg45T.tres := by decide +kernel
private theorem pg45Tf10 : porTres pg45M pg45T.t pg45T.v pg45T.d pg45T.separador := by decide +kernel
private theorem prodpg45T : Probada pg45M pg45T :=
  ⟨pg45Tf0,pg45Tf1,pg45Tf2,pg45Tf3,pg45Tf4,pg45Tf5,pg45Tf6,pg45Tf7,pg45Tf8,pg45Tf9,pg45Tf10⟩

private noncomputable def pg45Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-45-0.ped"
private theorem okpg45Y0 : pg45Y0.todas
    (Testigo.ver columnas pg45F.carta pg45T.inicio sinGiros) := by decide +kernel

noncomputable def pg45Banco : Banco := (bancoP pg45Y0)

theorem pg45Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg45M A 45) :
    Acredita (Excepcion A columnas) pg45Banco := by
  have a := listapg45F.menu reglaspg45G (M:=A) h
  have u := prodpg45T.correcta (M:=A) h z
  exact (aceptaP z a u (no_gira _) okpg45Y0)

#print axioms pg45Verificado

end Particion592.Nucleo.Caso5
