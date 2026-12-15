import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg28extra : Nat := tomaNumero% "datos/P5-28.extra"
noncomputable def pg28M : Mundo := presenta baseL 28 pg28extra

private noncomputable def pg28G : Grupo := tomaGrupo% "datos/P5-28.serie"
private theorem pg28Gf0 : pg28G.t.bien pg28M.n pg28M.w := by decide +kernel
private theorem pg28Gf1 : buscar pg28M pg28G.b pg28G.mascara pg28G.t.a pg28G.d.a pg28G.a := by decide +kernel
private theorem pg28Gf2 : buscar pg28M pg28G.b pg28G.mascara pg28G.t.b pg28G.d.b pg28G.l := by decide +kernel
private theorem pg28Gf3 : buscar pg28M pg28G.b pg28G.mascara pg28G.t.c pg28G.d.c pg28G.c := by decide +kernel
private theorem pg28Gf4 : enlaza pg28M pg28G.t pg28G.d 1 pg28G.u := by decide +kernel
private theorem pg28Gf5 : enlaza pg28M pg28G.t pg28G.d 2 pg28G.v := by decide +kernel
private theorem pg28Gf6 : enlaza pg28M pg28G.t pg28G.d 3 pg28G.w := by decide +kernel
private theorem reglaspg28G : Reglas pg28M pg28G :=
  ⟨pg28Gf0,pg28Gf1,pg28Gf2,pg28Gf3,pg28Gf4,pg28Gf5,pg28Gf6⟩

private noncomputable def pg28F : Placa := tomaPlaca% "datos/P5-28.placa"
private theorem pg28Ff0 : pg28F.normal := by decide +kernel
private theorem pg28Ff1 : sinLetras pg28F.n pg28F.nodos := by decide +kernel
private theorem pg28Ff2 : pg28F.giros := by decide +kernel
private theorem pg28Ff3 : seguidas pg28F.m pg28F.nodos pg28F.cola pg28F.reforzar := by decide +kernel
private theorem pg28Ff4 : presenteEn pg28F.n pg28F.nodos pg28F.pago pg28F.acierto := by decide +kernel
private theorem pg28Ff5 : presenteEn pg28F.n pg28F.nodos pg28F.falta pg28F.fallo := by decide +kernel
private theorem pg28Ff6 : buscar pg28M pg28G.b pg28G.mascara pg28F.idiomas pg28F.destinos pg28F.busqueda := by decide +kernel
private theorem pg28Ff7 : saltos pg28M pg28F.n pg28F.nodos pg28F.falta pg28F.idiomas pg28F.destinos := by decide +kernel
private theorem pg28Ff8 : bordes pg28M.n pg28F.n pg28G.t pg28F.nodos pg28F.pago pg28F.cola := by decide +kernel
private theorem pg28Ff9 : pg28F.publica := by decide +kernel
private theorem listapg28F : Lista pg28M pg28G pg28F :=
  ⟨pg28Ff0,pg28Ff1,pg28Ff2,pg28Ff3,pg28Ff4,pg28Ff5,pg28Ff6,pg28Ff7,pg28Ff8,pg28Ff9⟩

private noncomputable def pg28T : TablaProducto := tomaProducto% "datos/P5-28.prod"
private theorem pg28Tf0 : pg28M.w=28 := by decide +kernel
private theorem pg28Tf1 : acaba pg28M.n pg28T.t := by decide +kernel
private theorem pg28Tf2 : registro pg28M.m pg28T.inicio.cant pg28T.t pg28T.inicio.datos := by decide +kernel
private theorem pg28Tf3 : indica pg28M.m pg28T.lista pg28T.inicio.control := by decide +kernel
private theorem pg28Tf4 : carga pg28M.m pg28T.lista pg28T.t pg28T.v pg28T.completar := by decide +kernel
private theorem pg28Tf5 : buscar pg28M pg28T.b pg28T.mascara pg28T.t.a pg28T.d.x pg28T.da := by decide +kernel
private theorem pg28Tf6 : buscar pg28M pg28T.b pg28T.mascara pg28T.t.b pg28T.d.y pg28T.db := by decide +kernel
private theorem pg28Tf7 : enLetra pg28M pg28T.t pg28T.d 1 pg28T.uno := by decide +kernel
private theorem pg28Tf8 : enLetra pg28M pg28T.t pg28T.d 2 pg28T.dos := by decide +kernel
private theorem pg28Tf9 : enLetra pg28M pg28T.t pg28T.d 3 pg28T.tres := by decide +kernel
private theorem pg28Tf10 : porTres pg28M pg28T.t pg28T.v pg28T.d pg28T.separador := by decide +kernel
private theorem prodpg28T : Probada pg28M pg28T :=
  ⟨pg28Tf0,pg28Tf1,pg28Tf2,pg28Tf3,pg28Tf4,pg28Tf5,pg28Tf6,pg28Tf7,pg28Tf8,pg28Tf9,pg28Tf10⟩

private noncomputable def pg28Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-28-0.ped"
private theorem okpg28Y0 : pg28Y0.todas
    (Testigo.ver columnas pg28F.carta pg28T.inicio sinGiros) := by decide +kernel

private noncomputable def pg28Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-28-1.ped"
private theorem okpg28Y1 : pg28Y1.todas
    (Testigo.ver columnas pg28F.carta pg28T.inicio sinGiros) := by decide +kernel

private noncomputable def pg28Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-28-2.ped"
private theorem okpg28Y2 : pg28Y2.todas
    (Testigo.ver columnas pg28F.carta pg28T.inicio sinGiros) := by decide +kernel

private noncomputable def pg28Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-28-3.ped"
private theorem okpg28Y3 : pg28Y3.todas
    (Testigo.ver columnas pg28F.carta pg28T.inicio sinGiros) := by decide +kernel

private noncomputable def pg28Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-28-4.ped"
private theorem okpg28Y4 : pg28Y4.todas
    (Testigo.ver columnas pg28F.carta pg28T.inicio sinGiros) := by decide +kernel

noncomputable def pg28Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg28Y0) (bancoP pg28Y1)) (Coleccion.rama (bancoP pg28Y2) (Coleccion.rama (bancoP pg28Y3) (bancoP pg28Y4))))

theorem pg28Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg28M A 28) :
    Acredita (Excepcion A columnas) pg28Banco := by
  have a := listapg28F.menu reglaspg28G (M:=A) h
  have u := prodpg28T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg28Y0) (aceptaP z a u (no_gira _) okpg28Y1)) (acreditar (aceptaP z a u (no_gira _) okpg28Y2) (acreditar (aceptaP z a u (no_gira _) okpg28Y3) (aceptaP z a u (no_gira _) okpg28Y4))))

#print axioms pg28Verificado

end Particion592.Nucleo.Caso5
