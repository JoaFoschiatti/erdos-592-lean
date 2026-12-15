import LeerEspejoK
import LocCaso8
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso8
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg29extra : Nat := tomaNumero% "datos/P8-29.extra"
noncomputable def pg29M : Mundo := presenta baseL 29 pg29extra

private noncomputable def pg29G : Grupo := tomaGrupo% "datos/P8-29.serie"
private theorem pg29Gf0 : pg29G.t.bien pg29M.n pg29M.w := by decide +kernel
private theorem pg29Gf1 : buscar pg29M pg29G.b pg29G.mascara pg29G.t.a pg29G.d.a pg29G.a := by decide +kernel
private theorem pg29Gf2 : buscar pg29M pg29G.b pg29G.mascara pg29G.t.b pg29G.d.b pg29G.l := by decide +kernel
private theorem pg29Gf3 : buscar pg29M pg29G.b pg29G.mascara pg29G.t.c pg29G.d.c pg29G.c := by decide +kernel
private theorem pg29Gf4 : enlaza pg29M pg29G.t pg29G.d 1 pg29G.u := by decide +kernel
private theorem pg29Gf5 : enlaza pg29M pg29G.t pg29G.d 2 pg29G.v := by decide +kernel
private theorem pg29Gf6 : enlaza pg29M pg29G.t pg29G.d 3 pg29G.w := by decide +kernel
private theorem reglaspg29G : Reglas pg29M pg29G :=
  ⟨pg29Gf0,pg29Gf1,pg29Gf2,pg29Gf3,pg29Gf4,pg29Gf5,pg29Gf6⟩

private noncomputable def pg29F : Placa := tomaPlaca% "datos/P8-29.placa"
private theorem pg29Ff0 : pg29F.normal := by decide +kernel
private theorem pg29Ff1 : sinLetras pg29F.n pg29F.nodos := by decide +kernel
private theorem pg29Ff2 : pg29F.giros := by decide +kernel
private theorem pg29Ff3 : seguidas pg29F.m pg29F.nodos pg29F.cola pg29F.reforzar := by decide +kernel
private theorem pg29Ff4 : presenteEn pg29F.n pg29F.nodos pg29F.pago pg29F.acierto := by decide +kernel
private theorem pg29Ff5 : presenteEn pg29F.n pg29F.nodos pg29F.falta pg29F.fallo := by decide +kernel
private theorem pg29Ff6 : buscar pg29M pg29G.b pg29G.mascara pg29F.idiomas pg29F.destinos pg29F.busqueda := by decide +kernel
private theorem pg29Ff7 : saltos pg29M pg29F.n pg29F.nodos pg29F.falta pg29F.idiomas pg29F.destinos := by decide +kernel
private theorem pg29Ff8 : bordes pg29M.n pg29F.n pg29G.t pg29F.nodos pg29F.pago pg29F.cola := by decide +kernel
private theorem pg29Ff9 : pg29F.publica := by decide +kernel
private theorem listapg29F : Lista pg29M pg29G pg29F :=
  ⟨pg29Ff0,pg29Ff1,pg29Ff2,pg29Ff3,pg29Ff4,pg29Ff5,pg29Ff6,pg29Ff7,pg29Ff8,pg29Ff9⟩

private noncomputable def pg29T : TablaProducto := tomaProducto% "datos/P8-29.prod"
private theorem pg29Tf0 : pg29M.w=28 := by decide +kernel
private theorem pg29Tf1 : acaba pg29M.n pg29T.t := by decide +kernel
private theorem pg29Tf2 : registro pg29M.m pg29T.inicio.cant pg29T.t pg29T.inicio.datos := by decide +kernel
private theorem pg29Tf3 : indica pg29M.m pg29T.lista pg29T.inicio.control := by decide +kernel
private theorem pg29Tf4 : carga pg29M.m pg29T.lista pg29T.t pg29T.v pg29T.completar := by decide +kernel
private theorem pg29Tf5 : buscar pg29M pg29T.b pg29T.mascara pg29T.t.a pg29T.d.x pg29T.da := by decide +kernel
private theorem pg29Tf6 : buscar pg29M pg29T.b pg29T.mascara pg29T.t.b pg29T.d.y pg29T.db := by decide +kernel
private theorem pg29Tf7 : enLetra pg29M pg29T.t pg29T.d 1 pg29T.uno := by decide +kernel
private theorem pg29Tf8 : enLetra pg29M pg29T.t pg29T.d 2 pg29T.dos := by decide +kernel
private theorem pg29Tf9 : enLetra pg29M pg29T.t pg29T.d 3 pg29T.tres := by decide +kernel
private theorem pg29Tf10 : porTres pg29M pg29T.t pg29T.v pg29T.d pg29T.separador := by decide +kernel
private theorem prodpg29T : Probada pg29M pg29T :=
  ⟨pg29Tf0,pg29Tf1,pg29Tf2,pg29Tf3,pg29Tf4,pg29Tf5,pg29Tf6,pg29Tf7,pg29Tf8,pg29Tf9,pg29Tf10⟩

private noncomputable def pg29Z : Pliego := tomaPliego% "datos/P8-29.esp"
private theorem pg29If0 : cumpleCero pg29M.n pg29Z.x pg29Z.valor := by decide +kernel
private theorem pg29If1 : buscar pg29M 29 pg29G.mascara pg29Z.x.pred pg29Z.x.bruto pg29Z.x.direcciones := by decide +kernel
private theorem pg29If2 : verificarArco pg29M pg29Z.x pg29Z.y pg29Z.valor 1 pg29Z.d.a := by decide +kernel
private theorem pg29If3 : verificarArco pg29M pg29Z.x pg29Z.y pg29Z.valor 2 pg29Z.d.b := by decide +kernel
private theorem pg29If4 : verificarArco pg29M pg29Z.x pg29Z.y pg29Z.valor 3 pg29Z.d.c := by decide +kernel
private theorem pg29I : Movimientos pg29M 29 pg29G.mascara pg29Z.x pg29Z.y pg29Z.valor pg29Z.d :=
  ⟨pg29If0,pg29If1,pg29If2,pg29If3,pg29If4⟩
private theorem pg29Df0 : cumpleCero pg29M.n pg29Z.y pg29Z.valor := by decide +kernel
private theorem pg29Df1 : buscar pg29M 29 pg29G.mascara pg29Z.y.pred pg29Z.y.bruto pg29Z.y.direcciones := by decide +kernel
private theorem pg29Df2 : verificarArco pg29M pg29Z.y pg29Z.x pg29Z.valor 1 pg29Z.e.a := by decide +kernel
private theorem pg29Df3 : verificarArco pg29M pg29Z.y pg29Z.x pg29Z.valor 2 pg29Z.e.b := by decide +kernel
private theorem pg29Df4 : verificarArco pg29M pg29Z.y pg29Z.x pg29Z.valor 3 pg29Z.e.c := by decide +kernel
private theorem pg29D : Movimientos pg29M 29 pg29G.mascara pg29Z.y pg29Z.x pg29Z.valor pg29Z.e :=
  ⟨pg29Df0,pg29Df1,pg29Df2,pg29Df3,pg29Df4⟩

private theorem pg29par : sincronas pg29Z.d pg29Z.e := by decide +kernel
private theorem pg29letras : muestraE pg29M pg29Z.x pg29Z.y pg29Z.lenguas := by decide +kernel

private noncomputable def pg29espejos := pg29Z.lenguas
private theorem pg29gira {A : Mundo} (h : Coinciden pg29M A 29) :
    pg29espejos.fiel A :=
  pliego_bien (p:=pg29Z) pg29I pg29D (by decide +kernel) (by decide +kernel)
    pg29par pg29letras h

private noncomputable def pg29Y0 : Coleccion Testigo := tomaTestigos% "datos/P8-29-0.ped"
private theorem okpg29Y0 : pg29Y0.todas
    (Testigo.ver columnas pg29F.carta pg29T.inicio pg29espejos) := by decide +kernel

private noncomputable def pg29Y1 : Coleccion Testigo := tomaTestigos% "datos/P8-29-1.ped"
private theorem okpg29Y1 : pg29Y1.todas
    (Testigo.ver columnas pg29F.carta pg29T.inicio pg29espejos) := by decide +kernel

private noncomputable def pg29Y2 : Coleccion Testigo := tomaTestigos% "datos/P8-29-2.ped"
private theorem okpg29Y2 : pg29Y2.todas
    (Testigo.ver columnas pg29F.carta pg29T.inicio pg29espejos) := by decide +kernel

private noncomputable def pg29Y3 : Coleccion Testigo := tomaTestigos% "datos/P8-29-3.ped"
private theorem okpg29Y3 : pg29Y3.todas
    (Testigo.ver columnas pg29F.carta pg29T.inicio pg29espejos) := by decide +kernel

private noncomputable def pg29Y4 : Coleccion Testigo := tomaTestigos% "datos/P8-29-4.ped"
private theorem okpg29Y4 : pg29Y4.todas
    (Testigo.ver columnas pg29F.carta pg29T.inicio pg29espejos) := by decide +kernel

noncomputable def pg29Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg29Y0) (bancoP pg29Y1)) (Coleccion.rama (bancoP pg29Y2) (Coleccion.rama (bancoP pg29Y3) (bancoP pg29Y4))))

theorem pg29Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg29M A 29) :
    Acredita (Excepcion A columnas) pg29Banco := by
  have a := listapg29F.menu reglaspg29G (M:=A) h
  have u := prodpg29T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (pg29gira h) okpg29Y0) (aceptaP z a u (pg29gira h) okpg29Y1)) (acreditar (aceptaP z a u (pg29gira h) okpg29Y2) (acreditar (aceptaP z a u (pg29gira h) okpg29Y3) (aceptaP z a u (pg29gira h) okpg29Y4))))

#print axioms pg29Verificado

end Particion592.Nucleo.Caso8
